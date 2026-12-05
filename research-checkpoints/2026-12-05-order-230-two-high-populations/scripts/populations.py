import ast,sys
line=open(sys.argv[1]).read().splitlines()[-1]
assert line.startswith('E7 population counts: ')
sizes=sorted(ast.literal_eval(line.split(': ',1)[1]))
assert sizes==[21,22,23,24,27]
components=[(13,'star')]+[(i,'E7') for i in sizes]+[(i,'2/14') for i in range(28,61,14)]+[(i,'7/7') for i in range(28,61,7)]
components.sort()
def partitions(rest,i=0,p=()):
 if not rest:
  yield p
 for j in range(i,len(components)):
  z=components[j]
  if 0<z[0]<=rest:yield from partitions(rest-z[0],j,p+(z,))
out=list(partitions(60))
assert out==[((13,'star'),(13,'star'),(13,'star'),(21,'E7')),
             ((13,'star'),(23,'E7'),(24,'E7'))],out
for row in out:print(row)
