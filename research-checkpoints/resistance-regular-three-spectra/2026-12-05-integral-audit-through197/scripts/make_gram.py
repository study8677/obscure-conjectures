from pathlib import Path
import sys
src,out=map(Path,sys.argv[1:]);s=src.read_text();i=s.index(' throw runtime_error(v);')
out.write_text(s[:i]+''' if(v=="196_24_26_4")return {4,494,143,53,9,13,1,3,24,26,{{-3,-4},{-4,-6}},3};
 if(v=="196_31_33_4")return {4,858,24,172,14,18,1,5,31,33,{{-5,-6},{-6,-8}},1};
'''+s[i:])
