from itertools import zip_longest
import certify_frames as cf
import sys,json
cf.CASES['195_45_48_2']=(2,195,45,48,5,39,50,56,139,1530,1,1)
cf.CASES['195_47_48_2']=(2,195,47,48,7,39,50,164,31,1376,1,1)
cf.CASES['196_24_26_4']=(4,196,24,26,2,21,28,143,53,494,1,1)
cf.CASES['196_31_33_4']=(4,196,31,33,2,28,35,24,172,858,1,1)
cf.CASES['198_28_31_4']=(4, 198, 28, 31, 3, 24, 33, 6, 192, 630, 1, 1)
cf.CASES['198_37_42_2']=(2, 198, 37, 42, 3, 33, 44, 56, 142, 3690, 3, 1)
cf.CASES['198_40_42_2']=(2, 198, 40, 42, 6, 33, 44, 104, 94, 3078, 3, 1)
cf.CASES['198_50_52_2']=(2, 198, 50, 52, 5, 44, 54, 93, 105, 1911, 1, 1)
cf.CASES['198_51_52_2']=(2, 198, 51, 52, 6, 44, 54, 184, 14, 1824, 1, 1)
cf.CASES['198_15_16_6']=(6,198,15,16,3,11,18,90,108,120,1,3)
cf.CASES["200_21_22_4"]=(4,200,21,22,5,15,24,96,104,950,5,1)
for r,h in ((2,12),(3,68),(4,124),(5,180)):
 cf.CASES[f"200_27_28_{r}"]=(r,200,27,28,6,20,30,200-h,h,336,1,1)
key,raw=sys.argv[1:3]
if len(sys.argv)==4:
 with open(raw) as r,open(sys.argv[3]) as f:
  for i,(row,c) in enumerate(zip_longest(r,f)):
   assert row is not None and c is not None
   j,tag,desc=json.loads(c);assert i==j
   base=cf.data(key,row)
   if tag=='P':assert cf.projection_check(key,base,desc)
   else:
    assert tag in ('F','N')
    assert cf.verify(cf.constraints(key,base,() if tag=='F' else list(range(cf.CASES[key][0]))),desc)
else:
 for i,row in enumerate(open(raw)):
  base=cf.data(key,row)
  if (p:=cf.projection(key,base)) is not None:
   assert cf.projection_check(key,base,p);print(json.dumps([i,'P',p]));continue
  for tag,choose in [('F',()),('N',list(range(cf.CASES[key][0])))]:
   system=cf.constraints(key,base,choose)
   if (c:=cf.find(system)) is not None:
    assert cf.verify(system,c);print(json.dumps([i,tag,c]));break
  else:print(json.dumps([i,'OPEN',None]))
