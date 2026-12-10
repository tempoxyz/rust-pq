"""Minimal ELF64 reader for the fixture (sections, .symtab lookup); no third-party modules."""
import struct, hashlib

SYMBOL = '_RNvNtNtCsaULGL9MIYPk_6slhdsa8shake25610stream_x866absorb'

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
    for s in secs:
        if s['type'] != 2:  # SHT_SYMTAB
            continue
        strs = secs[s['link']]
        for i in range(s['size'] // 24):
            st_name, st_info, st_other, st_shndx, st_value, st_size = struct.unpack_from('<IBBHQQ', data, s['off'] + 24 * i)
            n = data[strs['off'] + st_name:]
            n = n[:n.index(b'\0')].decode()
            if n == name:
                return st_value, st_size
    raise KeyError(name)

def file_off(secs, addr):
    for s in secs:
        if s['type'] == 1 and s['addr'] <= addr < s['addr'] + s['size']:
            return s['off'] + addr - s['addr']
    raise KeyError(hex(addr))

def load_elf(path):
    data = open(path, 'rb').read()
    secs = sections(data)
    addr, size = symbol(data, secs, SYMBOL)
    off = file_off(secs, addr)
    code = data[off:off + size]
    rod = [s for s in secs if s['name'] == '.rodata'][0]
    rodata = data[rod['off']:rod['off'] + rod['size']]
    return dict(data=data, sym_addr=addr, sym_size=size, sym_off=off, code=code,
                rodata_addr=rod['addr'], rodata=rodata, rodata_off=rod['off'],
                elf_sha256=hashlib.sha256(data).hexdigest(),
                code_sha256=hashlib.sha256(code).hexdigest(),
                rodata_sha256=hashlib.sha256(rodata).hexdigest())
