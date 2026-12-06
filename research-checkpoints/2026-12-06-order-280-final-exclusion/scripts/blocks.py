from k11_system import *
import sys,json
def dot(x,y):return sum(a*b for a,b in zip(x,y))
records={}
for line in open(sys.argv[1]):
    i,y=json.loads(line);assert i not in records
    records[i]=y
count=large=0
for id,(m,P) in enumerate(gen()):
    count+=1
    if m[7]>=5:
        # Five 8-subsets contain 40 incidences. If one point is in all five,
        # each other point can be in at most three, a contradiction.
        assert 5+10*3<40
        # Thus all 11 points occur in the complements, with at least seven
        # occurring once. Two must occur in the same complement.
        assert 2*11-5*3>5 and 5-1>3
        large+=1
        continue
    _,a,b,A,B=check(m,P)
    q=len(b);rhs=b+B
    y=records.pop(id)
    assert len(y)==len(rhs) and all(type(i) is int for i in y)
    assert all(i>=0 for i in y[q:])
    assert dot(y,rhs)<0 and all(dot(y,col)>=0 for col in zip(*(a+A)))
assert not records
print('K11 block count systems:',count,'large-8 obstruction',large,'exact integer separators',count-large)
