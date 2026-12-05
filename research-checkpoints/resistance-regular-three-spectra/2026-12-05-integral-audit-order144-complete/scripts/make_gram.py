from pathlib import Path
import subprocess,sys
preparer,src,prefix,out=map(Path,sys.argv[1:])
subprocess.run([sys.executable,str(preparer),str(src),str(prefix),str(out)],check=True)
s=out.read_text()
a='if(v=="144_15_16_5")return {5,320,68,76,9,13,2,3,15,16,{{-3,-5},{-5,-7}},2};'
b='if(v=="144_15_16_5")return {5,320,68,76,9,13,2,3,15,16,{{-3,-3},{-3,-3}},2};'
assert s.count(a)==1
out.write_text(s.replace(a,b))
