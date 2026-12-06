from fractions import Fraction as F
J=20
assert 37*F(76,3)-19*(20-F(29,3))-1-20*F(70,3)-40-(20-F(23,3)+1)==220
D=lambda r:3*(J+1)-(J+1)*r+r*r
E=lambda r,t:{(o,e,(J+1)*(e-o)+r*t) for o in range(max(0,r+t-J),min(r,t)+1) for e in (0,1) if ((J+1)*(e-o)+r*t)**2<=D(r)*D(t)}
assert [r for r in range(J+1) if D(r)>=0]==[0,1,2,3,18,19,20]
assert E(18,18)=={(16,1,9)}
assert E(18,19)=={(17,1,6),(17,0,-15),(18,1,-15)}
assert E(18,20)=={(18,1,3),(18,0,-18)}
assert E(18,3)=={(3,0,-9)}
assert {v for o,e,v in E(18,1) if not o}=={18}
assert {v for o,e,v in E(18,2) if o==1}=={15}
assert 400>43*(1+F(42,6)) and 400>43*(1+F(42,5)-F(42,25))
assert (-16+F(100,43))**2>(43-F(1,43))*F(105,43)
assert 361>25*(1+F(42,4))
assert F(8,3)>2+F(13,21) and F(24,7)>2+F(14,21)
