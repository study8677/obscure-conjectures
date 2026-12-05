from itertools import zip_longest
import json,sys
import certify_frames as cf
from maximal_groups import groups
K,file,proof,*groups_proof=sys.argv[1:]
cf.CASES['112_17_18_3']=(3,112,17,18,2,14,20,96,16,432,2,1)
cf.CASES['112_19_20_3']=(3,112,19,20,4,14,22,12,100,720,4,1)
cf.CASES['112_11_12_4']=(4,112,11,12,2,8,14,24,88,72,1,1)
r=cf.CASES[K][0];done=0
with open(file) as f,open(proof) as c:
    for i,(row,s) in enumerate(zip_longest(f,c)):
        assert row is not None and s is not None
        j,mode,*pay=json.loads(s)
        if groups_proof:
            k,row=row.split(' ',1);i=int(k)
        assert j==i
        B=cf.data(K,row)
        if mode=='PROJECTION':
            assert tuple(pay[0])==cf.projection(K,B)
        elif mode=='FARKAS':
            chosen,cert=pay
            assert chosen in ([],list(range(r))) and cf.verify(cf.constraints(K,B,tuple(chosen)),cert)
        else:
            assert mode=='RETAIN' and i==78 and len(groups_proof)==1
            x=groups(B); p=[json.loads(l) for l in open(groups_proof[0])]
            assert [tuple(s[0]) for s in p]==x and len(x)==3
            for J,chosen,cert in p:
                assert chosen in ([],list(range(r)),list(range(len(J))))
                assert cf.verify(cf.constraints(K,B,tuple(chosen),state=J),cert)
        done+=1
print(K,done,'exact basis exclusions')
