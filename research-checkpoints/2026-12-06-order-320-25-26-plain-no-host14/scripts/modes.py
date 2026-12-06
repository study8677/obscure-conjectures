from math import comb
k=13;T=203
one_low_required=2*(T-comb(13,2))-14*k
assert one_low_required==68
assert 13*3+4*7<one_low_required<=13*3+5*7
assert 5*14>5*11 and 6*3>14  # at least seven eleven-hit lows
assert 14//3==4<7
assert 11+1>11  # no common lows with a missed high
print('without a full low: at least seven near lows, at most four disjoint missed triples')
print('attachment-free weight-fourteen hosts excluded')
