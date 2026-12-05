from pathlib import Path
import sys
for x in sys.argv[1:]:
    p=Path(x)
    s=p.read_text()
    a=s.index('   for(I a=1;')
    b=s.index('   for(I j=1;',a)
    p.write_text(s[:a]+s[b:])
