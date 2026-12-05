from pathlib import Path
import sys,subprocess
src,prefix,out=map(Path,sys.argv[1:])
s=src.read_text();p=s.index(' throw runtime_error(v);')
s=s[:p]+''' if(v=="198_15_16_6")return {6,120,90,108,2,5,1,1,15,16,{{-2,-1},{-1,-1}},2};
'''+s[p:]
start='using V=array<I,5>;using M=array<V,5>;'
assert s.count(start)==1
s=s.replace(start,'using V=array<I,6>;using M=array<V,6>;')
mid=out.with_suffix('.base.cpp');mid.write_text(s)
subprocess.run([sys.executable,str(prefix),str(mid),str(out),'--pair-ranges'],check=True)
s=out.read_text()
old='const bool fastRank5 = label=="192_21_22_5";'
assert s.count(old)==1
s=s.replace(old,'const bool fastRank5 = label=="192_21_22_5" || label=="198_15_16_6";')
old='if(k<0||k>=5)throw runtime_error("prefix coordinate out of range");'
assert s.count(old)==1
s=s.replace(old,'if(k<0||k>=r||k>=6)throw runtime_error("prefix coordinate out of range");')
assert s.count('array<M,5> partA')==1
s=s.replace('array<M,5> partA','array<M,6> partA')
out.write_text(s)
