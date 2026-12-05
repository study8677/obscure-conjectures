from pathlib import Path
import sys
src,out=map(Path,sys.argv[1:])
s=src.read_text();i=s.index(' throw runtime_error(v);')
out.write_text(s[:i]+''' if(v=="195_45_48_2")return {2,1530,56,139,5,20,1,10,45,48,{{-11,-14},{-14,-17}},1};
 if(v=="195_47_48_2")return {2,1376,164,31,13,20,1,10,47,48,{{-15,-16},{-16,-17}},0};
'''+s[i:])
