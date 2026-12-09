#!/usr/bin/env python3
"""Second sandbox tier: confine this process with Landlock and a seccomp filter, then exec.

  python3 trust/confine.py [--rw DIR ...] [--min-abi N] -- COMMAND ...

Runs inside bubblewrap (sandbox.sh, replay.py, speclock.py) so that a hole in one tier is not
a hole in the run. It does not rely on bubblewrap's mounts:

  Landlock   every write-type filesystem right is handled; it is granted only beneath the --rw
             directories, /tmp and /dev/null. TCP bind and connect are handled and never granted
             (ABI 4+). Abstract unix sockets and signals to processes outside are scoped (ABI 6+).
  seccomp    no_new_privs, then a BPF filter: a foreign architecture (or x32 call) kills the
             process; ptrace, process_vm_*, mount and the new mount API, chroot/pivot_root,
             unshare/setns, clone with namespace flags, bpf, perf_event_open, module loading,
             kexec, keyrings, userfaultfd, open_by_handle_at, reboot, swap, clock and syslog
             calls fail with EPERM; io_uring fails with ENOSYS (libuv then falls back); sockets
             other than AF_UNIX fail with EAFNOSUPPORT; clone3 fails with ENOSYS so callers use
             clone, whose flags the filter can read.

Fails closed: if Landlock is missing, below --min-abi, or either step errors, the command does
not run and the exit status is 125. TRUST_SECCOMP=off execs the command unconfined with a
warning; every report then records the relaxation (taint.py) and the receipt is tainted.
"""
import ctypes
import errno
import os
import platform
import struct
import sys

LIBC = ctypes.CDLL(None, use_errno=True)
LIBC.syscall.restype = ctypes.c_long

# syscall numbers: (x86_64, aarch64)
NR = {
    "landlock_create_ruleset": (444, 444), "landlock_add_rule": (445, 445), "landlock_restrict_self": (446, 446),
    "ptrace": (101, 117), "process_vm_readv": (310, 270), "process_vm_writev": (311, 271),
    "mount": (165, 40), "umount2": (166, 39), "pivot_root": (155, 41), "chroot": (161, 51),
    "unshare": (272, 97), "setns": (308, 268), "bpf": (321, 280), "perf_event_open": (298, 241),
    "kexec_load": (246, 104), "kexec_file_load": (320, 294), "init_module": (175, 105),
    "finit_module": (313, 273), "delete_module": (176, 106), "keyctl": (250, 219), "add_key": (248, 217),
    "request_key": (249, 218), "userfaultfd": (323, 282), "open_by_handle_at": (304, 265),
    "name_to_handle_at": (303, 264), "reboot": (169, 142), "swapon": (167, 224), "swapoff": (168, 225),
    "acct": (163, 89), "settimeofday": (164, 170), "clock_settime": (227, 112), "syslog": (103, 116),
    "open_tree": (428, 428), "move_mount": (429, 429), "fsopen": (430, 430), "fsconfig": (431, 431),
    "fsmount": (432, 432), "fspick": (433, 433), "mount_setattr": (442, 442),
    "io_uring_setup": (425, 425), "io_uring_enter": (426, 426), "io_uring_register": (427, 427),
    "clone": (56, 220), "clone3": (435, 435), "socket": (41, 198),
}
DENY_EPERM = ["ptrace", "process_vm_readv", "process_vm_writev", "mount", "umount2", "pivot_root", "chroot",
              "unshare", "setns", "bpf", "perf_event_open", "kexec_load", "kexec_file_load", "init_module",
              "finit_module", "delete_module", "keyctl", "add_key", "request_key", "userfaultfd",
              "open_by_handle_at", "name_to_handle_at", "reboot", "swapon", "swapoff", "acct",
              "settimeofday", "clock_settime", "syslog", "open_tree", "move_mount", "fsopen", "fsconfig",
              "fsmount", "fspick", "mount_setattr"]
DENY_ENOSYS = ["io_uring_setup", "io_uring_enter", "io_uring_register", "clone3"]
CLONE_NS_FLAGS = 0x7E020000  # NEWNS | NEWCGROUP | NEWUTS | NEWIPC | NEWUSER | NEWPID | NEWNET
AF_UNIX = 1

# Landlock filesystem rights (uapi/linux/landlock.h)
WRITE_FILE, REMOVE_DIR, REMOVE_FILE = 1 << 1, 1 << 4, 1 << 5
MAKE_CHAR, MAKE_DIR, MAKE_REG, MAKE_SOCK, MAKE_FIFO, MAKE_BLOCK, MAKE_SYM = (1 << i for i in range(6, 13))
REFER, TRUNCATE, IOCTL_DEV = 1 << 13, 1 << 14, 1 << 15


def fail(msg):
    sys.stderr.write(f"confine: {msg}; refusing to run\n")
    os._exit(125)


def arch():
    m = platform.machine()
    if m == "x86_64":
        return 0, 0xC000003E
    if m in ("aarch64", "arm64"):
        return 1, 0xC00000B7
    fail(f"no seccomp table for {m}")


def sc(name, *args):
    r = LIBC.syscall(ctypes.c_long(NR[name][arch()[0]]), *args)
    if r < 0:
        e = ctypes.get_errno()
        raise OSError(e, f"{name}: {os.strerror(e)}")
    return r


def write_rights(abi):
    r = WRITE_FILE | REMOVE_DIR | REMOVE_FILE | MAKE_CHAR | MAKE_DIR | MAKE_REG | MAKE_SOCK | MAKE_FIFO \
        | MAKE_BLOCK | MAKE_SYM
    if abi >= 2:
        r |= REFER
    if abi >= 3:
        r |= TRUNCATE
    if abi >= 5:
        r |= IOCTL_DEV
    return r


def landlock(rw, min_abi):
    try:
        abi = sc("landlock_create_ruleset", None, ctypes.c_size_t(0), ctypes.c_uint32(1))
    except OSError as e:
        fail(f"Landlock unavailable ({e})")
    if abi < min_abi:
        fail(f"Landlock ABI {abi} is below the required {min_abi}")
    fs = write_rights(abi)
    net = 0b11 if abi >= 4 else 0  # BIND_TCP | CONNECT_TCP
    scoped = 0b11 if abi >= 6 else 0  # ABSTRACT_UNIX_SOCKET | SIGNAL
    attr = struct.pack("<QQQ", fs, net, scoped)
    size = 8 if abi < 4 else 16 if abi < 6 else 24
    buf = ctypes.create_string_buffer(attr[:size], size)
    rfd = sc("landlock_create_ruleset", buf, ctypes.c_size_t(size), ctypes.c_uint32(0))
    for d in list(rw) + ["/tmp"]:
        fd = os.open(d, os.O_PATH | os.O_CLOEXEC)
        rule = ctypes.create_string_buffer(struct.pack("<Qi", fs, fd), 12)
        sc("landlock_add_rule", ctypes.c_int(rfd), ctypes.c_int(1), rule, ctypes.c_uint32(0))
        os.close(fd)
    if os.path.exists("/dev/null"):
        fd = os.open("/dev/null", os.O_PATH | os.O_CLOEXEC)
        allowed = (WRITE_FILE | (TRUNCATE if abi >= 3 else 0)) & fs
        rule = ctypes.create_string_buffer(struct.pack("<Qi", allowed, fd), 12)
        sc("landlock_add_rule", ctypes.c_int(rfd), ctypes.c_int(1), rule, ctypes.c_uint32(0))
        os.close(fd)
    sc("landlock_restrict_self", ctypes.c_int(rfd), ctypes.c_uint32(0))
    os.close(rfd)
    return abi


# classic BPF
LD_W_ABS, JEQ_K, JSET_K, JGE_K, RET_K, ALU_AND_K = 0x20, 0x15, 0x45, 0x35, 0x06, 0x54
RET_ALLOW, RET_KILL_PROCESS, RET_ERRNO = 0x7FFF0000, 0x80000000, 0x00050000


def ins(code, k=0, jt=0, jf=0):
    return struct.pack("<HBBI", code, jt, jf, k & 0xFFFFFFFF)


def bpf_program():
    a, audit = arch()
    nr = lambda n: NR[n][a]
    p = [ins(LD_W_ABS, 4), ins(JEQ_K, audit, 1, 0), ins(RET_K, RET_KILL_PROCESS), ins(LD_W_ABS, 0)]
    if a == 0:  # x32 calls carry bit 30 on x86_64
        p += [ins(JGE_K, 0x40000000, 0, 1), ins(RET_K, RET_KILL_PROCESS)]
    for n in DENY_EPERM:
        p += [ins(JEQ_K, nr(n), 0, 1), ins(RET_K, RET_ERRNO | errno.EPERM)]
    for n in DENY_ENOSYS:
        p += [ins(JEQ_K, nr(n), 0, 1), ins(RET_K, RET_ERRNO | errno.ENOSYS)]
    # clone: flags are the first argument on both architectures (low 32 bits at offset 16)
    p += [ins(JEQ_K, nr("clone"), 0, 4), ins(LD_W_ABS, 16), ins(JSET_K, CLONE_NS_FLAGS, 0, 1),
          ins(RET_K, RET_ERRNO | errno.EPERM), ins(RET_K, RET_ALLOW)]
    # socket: only AF_UNIX
    p += [ins(JEQ_K, nr("socket"), 0, 4), ins(LD_W_ABS, 16), ins(JEQ_K, AF_UNIX, 1, 0),
          ins(RET_K, RET_ERRNO | errno.EAFNOSUPPORT), ins(RET_K, RET_ALLOW)]
    p += [ins(RET_K, RET_ALLOW)]
    return b"".join(p)


def seccomp():
    prog = bpf_program()
    filt = ctypes.create_string_buffer(prog, len(prog))

    class SockFprog(ctypes.Structure):
        _fields_ = [("len", ctypes.c_ushort), ("filter", ctypes.c_void_p)]
    fp = SockFprog(len(prog) // 8, ctypes.cast(filt, ctypes.c_void_p))
    if LIBC.prctl(22, 2, ctypes.byref(fp), 0, 0) != 0:  # PR_SET_SECCOMP, SECCOMP_MODE_FILTER
        fail(f"installing the seccomp filter failed ({os.strerror(ctypes.get_errno())})")


def main(argv):
    rw, min_abi = [], 1
    i = 0
    while i < len(argv) and argv[i] != "--":
        if argv[i] == "--rw":
            rw.append(argv[i + 1]); i += 2
        elif argv[i] == "--min-abi":
            min_abi = int(argv[i + 1]); i += 2
        else:
            sys.stderr.write(f"confine: unknown option {argv[i]}\n"); return 2
    cmd = argv[i + 1:]
    if not cmd:
        sys.stderr.write("confine: no command\n"); return 2
    if os.environ.get("TRUST_SECCOMP", "on") != "on":
        sys.stderr.write("confine: WARNING second tier off (TRUST_SECCOMP), the receipt will be tainted\n")
    else:
        try:
            if LIBC.prctl(38, 1, 0, 0, 0) != 0:  # PR_SET_NO_NEW_PRIVS (Landlock and seccomp need it)
                fail("prctl(PR_SET_NO_NEW_PRIVS) failed")
            landlock(rw, min_abi)
            seccomp()
        except OSError as e:
            fail(str(e))
    try:
        os.execvp(cmd[0], cmd)
    except OSError as e:
        sys.stderr.write(f"confine: cannot run {cmd[0]}: {e}\n")
        return 127


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
