from pathlib import Path
import sys
src,out=map(Path,sys.argv[1:]);s=src.read_text();i=s.index(' throw runtime_error(v);')
out.write_text(s[:i]+''' if(v=="144_23_24_3")return {3,1232,84,60,19,35,4,13,23,24,{{-21,-25},{-25,-29}},-1};
 if(v=="144_21_22_4")return {4,352,88,56,9,11,1,3,21,22,{{-3,-4},{-4,-5}},3};
'''+s[i:])
