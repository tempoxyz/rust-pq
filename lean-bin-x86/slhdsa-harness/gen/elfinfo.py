"""Minimal ELF64 reader for the harness fixture (sections, .symtab lookup); no third-party modules."""
import hashlib, struct

CRATE = 'CsdLNaA3BJlmE'
# (Lean name, ELF symbol), in the order of the Lean program's code segments.
SYMBOLS = [
    ('permute', '_RNvNt%s_6slhdsa8shake2567permute' % CRATE),
    ('finish', '_RNvMNt%s_6slhdsa8shake256NtB2_6Sponge6finish' % CRATE),
    ('bcmp', 'bcmp'),
    ('memcmp', 'memcmp'),
    ('memcpy', 'memcpy'),
    ('memset', 'memset'),
]
# The Keccak round-constant table inside .rodata: 24 little-endian 64-bit words.
RC_ADDR = 0x200b20
RC_LEN = 192


def sections(data):
    shoff, = struct.unpack_from('<Q', data, 0x28)
    shentsize, shnum, shstrndx = struct.unpack_from('<HHH', data, 0x3a)
    out = []
    for i in range(shnum):
        o = shoff + i * shentsize
        name, typ, flags, addr, off, size, link, info, align, entsize = struct.unpack_from('<IIQQQQIIQQ', data, o)
        out.append(dict(name_off=name, type=typ, flags=flags, addr=addr, off=off, size=size, link=link, entsize=entsize))
    strtab = out[shstrndx]
    for s in out:
        n = data[strtab['off'] + s['name_off']:]
        s['name'] = n[:n.index(b'\0')].decode()
    return out


def symbol(data, secs, name):
    found = []
    for s in secs:
        if s['type'] != 2:  # SHT_SYMTAB
            continue
        strs = secs[s['link']]
        for i in range(s['size'] // 24):
            st_name, st_info, st_other, st_shndx, st_value, st_size = struct.unpack_from('<IBBHQQ', data, s['off'] + 24 * i)
            n = data[strs['off'] + st_name:]
            n = n[:n.index(b'\0')].decode()
            if n == name:
                found.append((st_value, st_size))
    if len(found) != 1:
        raise KeyError('%s: %d matches' % (name, len(found)))
    return found[0]


def file_off(secs, addr, size=1):
    for s in secs:
        if s['type'] == 1 and s['addr'] <= addr and addr + size <= s['addr'] + s['size']:
            return s['off'] + addr - s['addr']
    raise KeyError(hex(addr))


def load_elf(path):
    data = open(path, 'rb').read()
    secs = sections(data)
    funcs = []
    for lean, sym in SYMBOLS:
        addr, size = symbol(data, secs, sym)
        off = file_off(secs, addr, size)
        code = data[off:off + size]
        funcs.append(dict(lean=lean, symbol=sym, addr=addr, size=size, off=off, code=code,
                          sha256=hashlib.sha256(code).hexdigest()))
    rod = [s for s in secs if s['name'] == '.rodata'][0]
    assert rod['addr'] <= RC_ADDR and RC_ADDR + RC_LEN <= rod['addr'] + rod['size']
    rc = data[rod['off'] + RC_ADDR - rod['addr']:rod['off'] + RC_ADDR - rod['addr'] + RC_LEN]
    return dict(data=data, funcs=funcs, rc_addr=RC_ADDR, rc=rc,
                rodata_addr=rod['addr'], rodata_size=rod['size'],
                elf_sha256=hashlib.sha256(data).hexdigest(),
                rc_sha256=hashlib.sha256(rc).hexdigest())
