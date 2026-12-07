from math import comb

def balanced(b, total):
    q,r=divmod(total,b)
    return (b-r)*comb(q,2)+r*comb(q+1,2)

for s,split in [(22,(7,16)),(24,(6,19))]:
    a,b=split
    assert all(j<=a or j>=b for j in range(s+1) if j*(s+1-j)<=5*(s+1))
    print(s,*split)
assert (697+3*23)//2==383 and (697+3*21)//2==380
assert 253+55+55<383 and 253+23+50+55<383
assert 210+78+78<380 and 210+93+76<380
local=[]
for t in range(2,6):
    u=13-t
    total=210+79+9*t+comb(u,2)+u+comb(t,2)
    local.append(total)
assert local == [374,374,376,380]
assert local[-1]-1==379
print(local)
assert balanced(17,24)==7>comb(4,2)
assert balanced(22,48)==30>comb(8,2)
print(7,30)
