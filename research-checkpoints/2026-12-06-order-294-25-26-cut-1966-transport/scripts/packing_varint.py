import lzma

def add(A,x):
    assert x>=0
    while x>=128:
        A.append((x&127)|128)
        x>>=7
    A.append(x)

def read_rows(payload):
    X=lzma.decompress(payload)
    i=0
    def get():
        nonlocal i
        n=s=0
        while True:
            y=X[i];i+=1
            n|=(y&127)<<s
            if y<128:return n
            s+=7
            assert s<128
    idx=-1
    while i<len(X):
        idx+=get()
        assert idx>=0
        n=get()
        j=-1
        z=[]
        for _ in range(n):
            d=get()
            assert d>0
            j+=d
            w=get()
            v=w//2 if w%2==0 else -(w//2)-1
            z.append((j,v))
        yield idx,z
    assert i==len(X)

def write_rows(rows):
    A=bytearray()
    prev=-1
    for i,R in rows:
        assert i>prev
        add(A,i-prev);prev=i
        vals=sorted(R)
        add(A,len(vals))
        j=-1
        for k,w in vals:
            assert k>j
            add(A,k-j);j=k
            add(A,2*w if w>=0 else -2*w-1)
    return lzma.compress(A,preset=6)
