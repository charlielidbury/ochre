import sys
def load(f):
    t={}
    for l in open(f, errors='ignore'):
        if l.startswith('#time'):
            _,n,ms=l.split(); t[n]=int(ms)
    return t
cs=["Arrays","ArrayLemmas","ArrayBench","Quicksort","HashMap","HashMapTests","HashMapLookup","HashMapLookupTests","HashMapLength","HashMapLengthTests","HashMapResize","HashMapResizeTests","DepVec"]
fam={'Arrays':["Arrays","ArrayLemmas","ArrayBench"],'Quicksort':["Quicksort"],'HashMap':[c for c in cs if c.startswith('HashMap')],'DepVec':["DepVec"]}
base=load('lvl0.txt')
progs=[n for n in base if n not in cs]
for f in sys.argv[1:]:
    t=load(f)
    row=[f]
    P=[n for n in progs if n in t]
    row.append("programs %d/%d blocks %.1fs vs %.1fs = %.2fx"%(len(P),len(progs),sum(t[n] for n in P)/1000,sum(base[n] for n in P)/1000,sum(t[n] for n in P)/max(1,sum(base[n] for n in P))))
    for k,v in fam.items():
        V=[n for n in v if n in t]
        if V: row.append("%s(%d/%d) %.1fs vs %.1fs = %.1fx"%(k,len(V),len(v),sum(t[n] for n in V)/1000,sum(base[n] for n in V)/1000,sum(t[n] for n in V)/sum(base[n] for n in V)))
    A=[n for n in base if n in t]
    row.append("ALL(%d) %.1fs vs %.1fs = %.2fx"%(len(A),sum(t[n] for n in A)/1000,sum(base[n] for n in A)/1000,sum(t[n] for n in A)/sum(base[n] for n in A)))
    print(" | ".join(row))
# verdict equality
def verd(f): return [l.rstrip('\n') for l in open(f, errors='ignore') if l.startswith(('ok ','FAIL','== '))]
b=verd('lvl0.txt')
for f in sys.argv[1:]:
    v=verd(f); n=len(v) if f!='lvl0.txt' else len(b)
    same = v[:-1]==b[:len(v)-1]
    print(f, 'verdict lines', len(v), 'of', len(b), 'identical-prefix', same, 'FAIL', sum(1 for l in v if l.startswith('FAIL')))
