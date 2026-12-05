from pathlib import Path
import sys
src,dst=map(Path,sys.argv[1:])
s=src.read_text()
p=s.index(' throw runtime_error(v);')
s=s[:p]+' if(v=="108_15_16_4")return {4,160,4,104,4,6,1,2,15,16,{{-2,-3},{-3,-4}},1};\n'+s[p:]
dst.write_text(s)
