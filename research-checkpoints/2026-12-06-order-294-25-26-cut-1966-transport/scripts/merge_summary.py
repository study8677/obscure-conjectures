from pathlib import Path
import sys
rows=[Path(s).read_text().split()for s in sys.argv[1:]]
assert len(rows)>0 and all(len(x)==6 and x[0]=='1966' and x[4]=='lattice' for x in rows)
print('1966',sum(int(x[1])for x in rows),sum(int(x[2])for x in rows),
      min(int(x[3])for x in rows),'lattice',sum(int(x[5])for x in rows))
