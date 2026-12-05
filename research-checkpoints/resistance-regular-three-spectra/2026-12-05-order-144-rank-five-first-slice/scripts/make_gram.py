from pathlib import Path
import subprocess,sys
src,prefix,out=map(Path,sys.argv[1:])
s=src.read_text();i=s.index(' throw runtime_error(v);')
mid=out.with_suffix('.base.cpp')
mid.write_text(s[:i]+'''
 if(v=="144_15_16_5")return {5,320,68,76,9,13,2,3,15,16,{{-3,-5},{-5,-7}},2};
'''+s[i:])
subprocess.run([sys.executable,str(prefix),str(mid),str(out),'--pair-ranges'],check=True)
s=out.read_text()
old='const bool fastRank5 = label=="192_21_22_5";'
assert s.count(old)==1
out.write_text(s.replace(old,'const bool fastRank5 = label=="192_21_22_5" || label=="144_15_16_5";'))
