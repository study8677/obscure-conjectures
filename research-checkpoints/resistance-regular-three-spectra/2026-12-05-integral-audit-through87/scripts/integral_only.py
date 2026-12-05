from pathlib import Path
import sys
for x in sys.argv[1:]:
    p=Path(x)
    s=p.read_text()
    begin=s.index('   for(I j=1;')
    j=s.index('{',begin)+1; depth=1
    while depth:
        depth+=(s[j]=='{')-(s[j]=='}');j+=1
    assert s[j:].startswith('\n  }')
    p.write_text(s[:begin]+s[j:])
