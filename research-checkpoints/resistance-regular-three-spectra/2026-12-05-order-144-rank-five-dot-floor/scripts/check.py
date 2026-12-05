from fractions import Fraction as F
import json
d,e=15,16
qlo,qhi=9,13
max_mix=max(i for i in range(-13,14,2) if i>=0 and i*i<=qlo*qhi)
assert max_mix==9
max_distinct_high=qhi-2
neighbor_target=(e-2)*qhi
by_degree=[]
for k in range(1,e+1,2):
    t=F(neighbor_target - ((e-k)*max_distinct_high+k*max_mix),2)
    assert t.denominator==1 and t==k+3
    by_degree.append([k,int(t)])
rows=[]
for q in (qlo,qhi):
    row={'squared_norm':q,'budget':2*q,
         'cost_for_5_neighbors_product_minus5':5*(q+5),
         'cost_for_5_neighbors_product_minus3':5*(q+3)}
    assert row['budget'] < row['cost_for_5_neighbors_product_minus5']
    assert row['budget'] < row['cost_for_5_neighbors_product_minus3']
    rows.append(row)
mins={(d,d):-3,(d,e):-5,(e,e):-7}
assert mins[(d,d)]==-3
assert all((w+3)//2<0 for k,m in mins.items() for w in range(m,-3,2))
print(json.dumps({'degree_norm_checks':rows,'min_same_profile_neighbors':by_degree,
                  'omitted_first_pairings':{'zero_low':[-7,-5],'one_low':[-5]},
                  'old_pair_minima':list(mins.values()),'new_pair_minimum':-3},
                 indent=2,sort_keys=True))
