from pathlib import Path
import sys
a,b=map(Path,sys.argv[1:]);s=a.read_text();i=s.index(' throw runtime_error(v);')
b.write_text(s[:i]+''' if(v=="112_17_18_3")return {3,432,96,16,11,15,2,5,17,18,{{-5,-7},{-7,-9}},0};
 if(v=="112_19_20_3")return {3,720,12,100,5,21,4,11,19,20,{{-19,-23},{-23,-27}},1};
 if(v=="112_11_12_4")return {4,72,24,88,1,3,1,1,11,12,{{-1,-2},{-2,-3}},1};
'''+s[i:])
