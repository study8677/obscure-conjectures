import json,sys
from root_census import input
D=[]
for i,G in input():
 if len(G)==12 and all(sum(row)==6 for row in G):D.append(G)
assert len(D)==7
print(json.dumps(D,separators=(',',':')))
