from collections import Counter
S=Counter()
for n in range(7,12):
 for m in range(1,13-n):
  for b7 in range(m+1):
   for b9 in range(m-b7+1):
    b11=m-b7-b9
    if (b9 and n<9) or (b11 and n<11):continue
    W=7*b7+9*b9+11*b11
    for a1 in range(n+1):
     for a3 in range(1,n-a1):
      a5=n-a1-a3
      D=a1+3*a3+5*a5-W
      if D%2:continue
      e=D//2
      if not 1<=e<=min(3*a3,5*a5,a3*a5):continue
      if e<(5-b7)*a5 or e<(3-m)*a3:continue
      S[e+min(a1,7*b7)]+=1
assert max(S)==17
print('maximum small odd k20 population with a heavier host:',max(S))
