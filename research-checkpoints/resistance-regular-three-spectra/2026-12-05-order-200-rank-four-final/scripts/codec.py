"""Lossless certificate ledger codec. F/N leaf index differences are varints."""
import io,json,sys
def put(x,o):
    assert type(x) is int and x>=0
    while x>=128:
        o.append(128|(x&127)); x>>=7
    o.append(x)

def readvar(f):
    n=shift=0
    while True:
        x=f.read(1)
        if not x:raise ValueError("truncated integer")
        k=x[0]
        n|=(k&127)<<shift
        if k<128:return n
        shift+=7

mode=sys.argv[1]
if mode=='pack':
    out=sys.stdout.buffer
    for i,line in enumerate(sys.stdin):
        j,t,p=json.loads(line);assert i==j
        arr=bytearray(t.encode('ascii'))
        if t in ('F','N'):
            p=sorted(p)
            put(len(p),arr)
            prev=-1
            for k,c in p:
                assert k>prev and type(c) is int
                put(k-prev-1,arr);prev=k
                put(2*c if c>=0 else -2*c-1,arr)
        else:
            raw=json.dumps(p,separators=(',',':')).encode('ascii')
            put(len(raw),arr);arr.extend(raw)
        out.write(arr)
elif mode=='unpack':
    f=sys.stdin.buffer;i=0
    while True:
        t=f.read(1)
        if not t:break
        t=t.decode('ascii');n=readvar(f)
        assert t in ('F','N','C','T','O','P')
        if t in ('F','N'):
            p=[];k=-1
            for _ in range(n):
                k+=1+readvar(f);c=readvar(f)
                p.append((k,-(c//2)-1 if c%2 else c//2))
        else:
            raw=f.read(n);assert len(raw)==n
            p=json.loads(raw)
        print(json.dumps([i,t,p],separators=(',',':')))
        i+=1
else:
    raise ValueError("unexpected mode")
