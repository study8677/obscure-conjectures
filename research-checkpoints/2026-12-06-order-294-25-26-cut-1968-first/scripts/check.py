def pack(q):
    return sorted((g,u,w,114+q-2*g,8+g-2*q)
                  for u in range(6)for w in (0,2,3,4,5,6)
                  for g in [13*u+12*w] if g+q<=75 and (114+q-2*g)%11==0
                  and 114+q-2*g>=0 and 8+g-2*q>=0)
assert pack(0)==[(13,1,0,88,21),(24,0,2,66,32)]
assert 13+88>85 and 13+66+(32+2)//3>85
assert not any(pack(q)for q in (3,7,9,14))
assert pack(10)==[(62,2,3,0,50)]
assert pack(12)==[(52,4,0,22,36),(63,3,2,0,47)]
print('cut-1968 packing and rank arithmetic verified')
