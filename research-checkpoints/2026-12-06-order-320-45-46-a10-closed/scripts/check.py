from fractions import Fraction as F
n,d,h,a,b,c=320,45,46,10,34,48
shift=F(b*c,n)
norm=lambda x:x*x+(1-b-c)*x+b*c-shift
def cap(i,j,e):
    x=shift+(i+j-b-c if e else 0)
    return max(w for w in range(n) if w<=x or (w-x)**2<=norm(i)*norm(j))
assert (norm(d),norm(h),shift)==(F(69,10),F(169,10),F(51,10))
assert (cap(h,h,1),cap(h,h,0),cap(d,h,1),cap(d,d,1),cap(d,d,0))==(32,22,24,20,12)
assert 10*norm(h)==169 and norm(h)-F(99,10)==7
assert (h-a)*norm(h)+h*(2*h-b-c+shift)==1303
assert 23>max(10,16,22) and 144>36 and c-a==38
assert F(n,c)==F(20,3) and F(14,2)>F(20,3)
assert all(s*(25-s)>144 for s in range(10,14))
def req(j,a):
    return 36*norm(h)-(j-1)*(j-F(171,10))-(a-1)*norm(h)-(48-j-a)*F(119,10)
for j in range(17,29):
    assert all(3-r+F(r*r,j+1)<0 for r in range(4,j-2))
    capj=max(1,26-j)*(j-3)
    vals=[req(j,a) for a in range(1,10) if j+a>=25 and (j+a)%2]
    assert vals and min(vals)>capj
    print(j,min(vals),capj)
assert req(16,9)==216>6*(16-3)
assert 9*16==144 and 4*34<144<5*29
print('Both host screens passed; 144 is not an allowable weight sum.')
