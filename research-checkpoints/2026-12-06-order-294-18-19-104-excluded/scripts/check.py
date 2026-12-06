import json,sys
from fractions import Fraction as F
from math import ceil
def d(x,y):return sum(a*b for a,b in zip(x,y))
def check(V):
 n=len(V)
 E=[[int(d(x,y)==4)for y in V]for x in V]
 D=list(map(sum,E));I=[i for i in range(n)if D[i]==7]
 assert I
 C=list(range(n))
 for i in range(n):
    for j in range(i):
        if E[i][j] and (D[i]==7 or D[j]==7):
            a,b=C[i],C[j];C=[a if x==b else x for x in C]
 assert len(set(C))==1
 # Every k=12 mark has 12 low neighbors with dot 6 to the common P type.
 # All other integer pairings must furnish at least the positive-sum amount.
 if 72*n+42*12>1584:
    print('E7 component: induced max',max(D),'size',n,'same-type frame contradiction')
    return
 Q=[[2 if i==j else E[i][j]for j in range(n)]for i in range(n)]
 z=[sum(Q[i][j]for j in I)for i in range(n)]
 M=len(I)
 W=9*M*M+7*sum(z[i]for i in I)-d(z,z)
 S=12*M
 need=ceil(F(S*S,W))
 cap=(1584-72*n)//42
 assert need>cap
 print('E7 component: induced max',max(D),'size',n,'low-neighbor count',need,'exceeds',cap)
A=[]
for l in open(sys.argv[1]):
 if not l.startswith('COMP '):continue
 m,n,*r=map(int,l.split()[1:])
 V=[r[i:i+8]for i in range(0,len(r),8)]
 assert len(V)==n==12 and m in (7,9)
 A.append(m);check(V)
assert sorted(A)==[7,9]
T=[]
for l in open(sys.argv[2]):
 if not l.startswith('['):continue
 V=json.loads(l);assert len(V)==16;T.append(V);check(V)
assert len(T)==6
assert 8*12==96 and 96+2*28*6==432
assert 432//64-1==5 and F(72,13)>5
N=ceil(F(96*96,432))
assert N==22 and 104%8==0 and (104//8)*N>190
print('Only eight-high stars; 13 disjoint low groups each need at least 22, but only 190 lows.')
print('Order 294, degree 18/19, 104 highs excluded.')
