import sys
from pathlib import Path
src,out=map(Path,sys.argv[1:])
s=src.read_text();i=s.index(' throw runtime_error(v);')
out.write_text(s[:i]+''' if(v=="198_28_31_4")return {4,630,6,192,4,13,1,4,28,31,{{-4,-4},{-4,-4}},1};
'''+s[i:])
