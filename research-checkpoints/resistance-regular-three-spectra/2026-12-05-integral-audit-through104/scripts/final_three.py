import json,sys
from rank_three_coupled import analyze
count=0
for line in open(sys.argv[1]):
    row,status,_=json.loads(line)
    if status!='RETAIN':continue
    count+=1
    n,d,e,r,m,H=row
    assert tuple(m).count(3)==1
    s,a=analyze(row,r[m.index(3)])
    print(json.dumps([row,s,a],separators=(',',':')))
    assert s=='CLOSED',row
assert count>0
