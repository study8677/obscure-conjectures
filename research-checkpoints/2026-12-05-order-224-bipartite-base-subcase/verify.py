from math import comb
# Remaining order-224 candidate: high degree 26, low degree 25,
# positive roots 4,20,28 and high population 60.
survivors=[]
whole=[]
for p in range(1,61):
 for q in range(p,61//p+1):
  k=28-p-q
  if k not in (8,10,12,14):continue
  e=comb(p-1,2)+comb(q-1,2)
  cmin=422-2*e-15*k
  cmax=min(k*max(p+min(q,25//p)-2,q+min(p,25//q)-2),(q-1)*(20-q)+(p-1)*(20-p))
  reasons=[]
  if cmin>cmax:reasons.append("triangle")
  if k==8 and (p,q) not in [(3,17),(4,16)]:reasons.append("prior-local-mode")
  if 47<p*q<60:reasons.append("component-budget")
  excluded=bool(reasons)
  print(p,q,p*q,k,cmin,cmax,','.join(reasons) if excluded else 'not excluded by this test')
  if not excluded:survivors.append((p,q))
  if p*q==60:whole.append((p,q,excluded))
print('whole-high cases:',whole)
assert whole==[(6,10,True)]
assert survivors and max(p for p,q in survivors)==4
print('component shapes not excluded by this test:',survivors)
