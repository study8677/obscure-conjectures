from pathlib import Path
import sys
a,b=map(Path,sys.argv[1:]);s=a.read_text();p=s.index(' throw runtime_error(v);')
b.write_text(s[:p]+''' if(v=="126_18_19_3")return {3,594,82,44,11,20,3,7,18,19,{{-10,-13},{-13,-16}},-1};
 if(v=="126_25_26_3")return {3,1350,26,100,25,34,3,14,25,26,{{-17,-20},{-20,-23}},1};
 if(v=="126_18_19_4")return {4,594,16,110,11,20,3,7,18,19,{{-10,-13},{-13,-16}},1};
'''+s[p:])
