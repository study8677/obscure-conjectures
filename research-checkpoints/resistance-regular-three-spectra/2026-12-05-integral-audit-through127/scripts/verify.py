from itertools import zip_longest
import json,sys
import certify_frames as cf
cf.CASES['126_18_19_3']=(3,126,18,19,3,14,21,82,44,594,3,1)
cf.CASES['126_25_26_3']=(3,126,25,26,3,21,28,26,100,1350,3,1)
cf.CASES['126_18_19_4']=(4,126,18,19,3,14,21,16,110,594,3,1)
K,raw,cert,n=sys.argv[1:]; R=cf.CASES[K][0]; count=0
with open(raw) as f,open(cert) as s:
    for i,(line,p) in enumerate(zip_longest(f,s)):
        assert line is not None and p is not None
        if R==4:
            z,line=line.split(' ',1);i=int(z)
        j,mode,*proof=json.loads(p);assert i==j
        B=cf.data(K,line)
        if mode=='PROJECTION':
            assert len(proof)==1 and tuple(proof[0])==cf.projection(K,B)
        else:
            assert mode=='FARKAS' and len(proof)==2 and proof[0] in ([],list(range(R)))
            assert cf.verify(cf.constraints(K,B,tuple(proof[0])),proof[1])
        count+=1
assert count==int(n)
print(K,count,'exact basis exclusions')
