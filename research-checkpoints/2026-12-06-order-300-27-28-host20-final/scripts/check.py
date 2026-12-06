import json,sys
from fractions import Fraction
from pathlib import Path
x=json.loads(Path(sys.argv[1]).read_text())
assert x["high_least_projector_norm_squared"]==10
assert x["least_projector_frame"]==(20-6)*(30-6)==336
D=x["host_degree"]
assert D==20 and x["high_internal_neighbors"]==D-1
assert x["neighbor_inner_product_sum"]==(28-6)*10
assert x["max_other_high_neighbor_pairing"]==0
m=x["max_low_neighbors_per_host_edge"]
assert m==30-D-2==8
p=x["neighbor_inner_product_sum"]-10*x["high_internal_neighbors"]
used=D*10**2+Fraction((D*p)**2,D*m)
budget=336*10
assert used==4250 and budget==3360 and used>budget
print("Host 20 squared-pairing lower bound:",used,"frame budget:",budget)
for H,b in x["cut_high_populations_and_positive_budgets"]:
    assert (H,b) in ((136,7),(192,8))
    r=(H+18)//19
    assert r>b
    print("High count:",H,"host directions required:",r,"allowed:",b)
