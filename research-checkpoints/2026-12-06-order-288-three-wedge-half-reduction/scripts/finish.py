import ast
from pathlib import Path
O={}
for line in Path('certificates/modes.txt').read_text().splitlines():
    head,rest=line.split(' bipartite only ')
    row=ast.literal_eval(head);k,a=rest.split(' input modes ',1)
    m=ast.literal_eval(a[a.index(' modes [')+7:])
    O[row[1],int(k)]=m
assert [len(O[d,0]) for d in (33,41,45)]==[17,19,19]
assert [len(O[d,1]) for d in (33,41,45)]==[16,18,18]
M=O[41,0]
small={5,6,7}
assert {(A,B)for k,A,B,t in M if A in small or B in small}=={(5,7),(6,6),(7,7)}
assert all(k>=30 for k,A,B,t in M if A in small)
assert [(A,B)for k,A,B,t in M if k==24]==[(2,18)]
assert all(k>=24 for k,A,B,t in M)
assert all((A==2 and k==24)for k,A,B,t in M if B==18)
H=124;e0=21
ub=44*H*(288-H)//288
k24_max=18*((H-e0)//18)
k24_min=(26*H-ub+1)//2
minimum=26*H-2*k24_max+4*e0
assert minimum>ub
assert all(A<=4 and B>=8 for k,A,B,t in M if A not in small)
print('41/42 small-host family impossible:',minimum,'mixed edges required, cap',ub)
print('41/42 remaining weight-18 host count at least',(k24_min+17)//18)

M=O[45,0]
assert [(k,A,B,t)for k,A,B,t in M if 7 in (A,B)]==[(34,7,7,[(6,360)])]
assert all(A<=4 and B>=10 for k,A,B,t in M if A!=7)
H=48
rem=H-28
assert rem==20
assert not any(A==1 and B==rem for k,A,B,t in M)
assert {(A,B)for k,A,B,t in M if B==10}=={(4,10)}
print('45/46 root 6: a K8 base would leave 20 highs; one or two large hosts cannot supply them.')
print('Both rows now require bipartite bases; neither spectrum is excluded.')
