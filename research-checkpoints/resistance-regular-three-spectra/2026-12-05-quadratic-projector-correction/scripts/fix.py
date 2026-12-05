from pathlib import Path
import sys
root,out=map(Path,sys.argv[1:])
diffs=[
 ("spectral_candidates.cpp","roots.cpp",
  "   if((2*n-h+l)*(2*n-h+l)<=3*n*n)continue;\n",
  "for(I l=3;","for(I l=2;",
  "radical(2*X+A*Y,Y,D)*ja<0","radical(2*X+A*Y,Y,D)*ja>0"),
 ("spectrum_by_degree_counts.cpp","degrees.cpp",
  "   if(v*v<=3*n*n)continue;\n",
  "for(I lo=3;","for(I lo=2;",
  "surd(2*X+A*Y,Y,D)*lo_j<0","surd(2*X+A*Y,Y,D)*lo_j>0")]
for src,dst,drop,minimum,weak,old,new in diffs:
    code=(root/src).read_text()
    for a,b in ((drop,""),(minimum,weak),(old,new)):
        assert code.count(a)==1,(src,a)
        code=code.replace(a,b)
    (out/dst).write_text(code)
