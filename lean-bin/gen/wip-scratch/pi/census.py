import re,glob,os,collections
R='/Users/alpharush/dev/spike/rust-pq-main/lean-bin/'
funcs={}
for f in glob.glob(R+'Harness/**/*Code.lean',recursive=True):
    t=open(f).read()
    m=re.search(r'def (\w+)Base : BitVec 64 := 0x([0-9a-f]+)#64',t)
    w=re.search(r'def (\w+)Words : List \(BitVec 32\) := \[(.*?)\]',t,re.S)
    if not m: print('nobase',f); continue
    n=len(re.findall(r'#32',w.group(2)))
    funcs[m.group(1)]=(int(m.group(2),16),n,os.path.relpath(f,R))
ext={'memcpy':0x22f5f0,'memset':0x22f780,'memcmp':0x22f884}
def owner(v):
    for k,(b,n,_) in funcs.items():
        if b<=v<b+4*n: return k,v==b
    return None,None
groups=collections.defaultdict(list)
for f in sorted(glob.glob(R+'Harness/**/*.lean',recursive=True)):
    t=open(f).read()
    ins=set(); ents=set()
    for m in re.finditer(r'0x(2[123][0-9a-f]{4})#64',t):
        v=int(m.group(1),16); k,e=owner(v)
        if k is None:
            if v in ext.values(): ents.add([a for a,b in ext.items() if b==v][0])
            else: ins.add('?'+hex(v))
        elif e: ents.add(k)
        else: ins.add(k)
    hc=set(re.findall(r'(\w+)_hasCode',t))
    rel=os.path.relpath(f,R)
    groups[tuple(sorted(ins))].append(rel.split('/')[-1])
    if len(ins)>1 or any(i.startswith('?') for i in ins): print('MULTI',rel,ins,ents)
for k,v in sorted(groups.items()): print(k,len(v),' '.join(v)[:400])
print({k:(hex(b),n) for k,(b,n,_) in funcs.items()})
