import sys,re
from collections import Counter
counts=Counter()
for row in open(sys.argv[1]):
    if not row.startswith('survivor 240 '):continue
    n,d,h,a,b,c,r,s,t,H=map(int,re.findall(r'\d+',row))
    assert n==240 and r+s+t==239
    key=(d,h,a,b,c,H)
    if r==1:tag='simple-root'
    elif r==2:tag='rank-two'
    elif (d,h,a,b,c)==(17,18,4,12,20):tag='degree-17/18 family'
    elif key in {(27,28,6,20,30,196),(35,38,4,30,40,134),(35,38,4,30,40,212),(50,53,1,48,55,218)}:tag='four cuts'
    elif key in {(27,28,6,20,30,28),(27,28,6,20,30,84),(27,28,6,20,30,140),(43,46,2,40,48,74),(44,45,2,40,48,222)}:tag='five exclusions'
    elif key==(33,34,2,30,36,40):tag='degree-33/34'
    elif key==(27,28,2,24,30,48):tag='48-high rank-six'
    else:
        assert key==(37,38,6,30,40,104) and r==4 and s==44 and t==191, key
        tag='final rank-four'
    counts[tag]+=1
    print(key,tag)
assert counts==Counter({'simple-root':16,'rank-two':15,'degree-17/18 family':7,'four cuts':4,
                        'five exclusions':5,'degree-33/34':1,'48-high rank-six':1,'final rank-four':1})
