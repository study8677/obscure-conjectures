from fractions import Fraction as F
B,p=28,4
row=(B*p-p*p)//4-p//2
required=4*p
deficit=row-required
assert (row,required,deficit)==(22,16,6)
w={(z,e):F(z*z,4)+F(z,2)-e*z for z in (-4,-2,0,2,4)for e in (0,1)}
assert min(w.values())>=0
assert all(w[z,int(z>0)]==2 and w[z,int(z<0)]==6 for z in (-4,4))
assert all(w[z,int(z>0)]==0 and w[z,int(z<0)]==2 for z in (-2,2))
groups=[(a,b)for a in range(1+deficit//2+1)for b in range(1+deficit//2+1)if 4*(a+b)==B]
assert groups==[(3,4),(4,3)]
assert 2*(4-1)==deficit and 2*(3-1)+4>deficit and 2*(3-1)<deficit
print(f'upper {row}; required {required}; row deficit {deficit}')
print(f'parity group-size pairs {groups}; a size-three row would have deficit four, contradiction')
