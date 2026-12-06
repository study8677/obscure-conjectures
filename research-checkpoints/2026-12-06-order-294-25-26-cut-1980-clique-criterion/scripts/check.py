assert 2*18+10*10-14==122
assert max(5*u+10*(14-u) for u in range(4,15))==120
for g in range(12):
 b=14+g
 assert 16*(122-g-b)+14*g+18*b==1980
 assert 3*(b-16)<5*g
 print(f'k14 count {g}: any even or odd biregular k18 component uses too much exceptional surplus')
