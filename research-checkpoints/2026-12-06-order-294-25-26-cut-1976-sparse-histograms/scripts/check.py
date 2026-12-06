for g in (0,13,24,26):
 a=110-2*g
 assert a%11 or a>85
 print(f'zero k20, k14 count {g}: k16 count {a} violates the clique divisibility/rank budget')
for q,b in enumerate((47,32,17,17),1):
 h=[]
 for l in range(1,q+1):
  for B in range(3,20):
   if (7*B-l)%3==0 and 7*B-l<=b:h.append((l,B))
 assert h==([(1,4)]if q<=2 else [])
 print(f'positive k20, count {q}: only possible leaf shapes {h}, independently excluded')
