"""Replace only the inner Gram code search by exact projected norm ranges."""
from pathlib import Path
import sys
p,q=map(Path,sys.argv[1:3])
assert sys.argv[3:] in ([],['--pair-ranges'])
s=p.read_text()
a=s.index('   V w{};vector<V> pool[2];')
b=s.index('    if(pool[a].empty()',a)
piece=s[a:b]
i=piece.index('    function<void(int)> code')
rewrite=piece[:i]+'''    auto div_floor=[](I a0,I b0){I q0=a0/b0;return q0-(a0%b0<0);};
    auto div_ceil=[](I a0,I b0){I q0=a0/b0;return q0+(a0%b0>0);};
    auto code=[&](auto&& self,int k)->void {
     if(k<0||k>=5)throw runtime_error("prefix coordinate out of range");
     const auto &F=(k==r-1?A:partA[k]);
     I aa=F[k][k],bb=0,cc=-q[a]*(k==r-1?D:partD[k]);
     for(int i=0;i<k;i++){bb+=F[i][k]*w[i];for(int j=0;j<k;j++)cc+=F[i][j]*w[i]*w[j];}
     I disc=bb*bb-aa*cc;if(disc<0)return;
     I s=root(disc);
     if(k==r-1){
      if(s*s!=disc)return;
      if((-bb+s)%aa==0)accept((-bb+s)/aa);
      if(s&&(-bb-s)%aa==0)accept((-bb-s)/aa);
      return;
     }
     I lo=max((I)c.L[a][t[k]],div_ceil(-s-bb,aa));
     I hi=min(bounds[a][k],div_floor(s-bb,aa));
     for(I x=solve(lo);x<=hi;x+=c.mod){
      if(a==t[k]&&x==q[a])continue;
      w[k]=x;self(self,k+1);
     }
    };
    code(code,0);
'''
s=s[:a]+'''   const bool fastRank5 = label=="192_21_22_5";
   array<M,5> partA{}; V partD{}; array<V,2> bounds{};
   for(int a=0;a<2;a++)for(int k=0;k<r;k++)bounds[a][k]=root((I)q[a]*q[t[k]]);
   if(fastRank5){
    for(int k=0;k<r-1;k++){
     partD[k]=det(G,k+1);
     if(partD[k]<=0)throw runtime_error("non-positive prefix minor");
     for(int i=0;i<=k;i++)for(int j=i;j<=k;j++)
      partA[k][i][j]=partA[k][j][i]=adj(G,k+1,i,j);
    }
   }
'''+rewrite+s[b:]
# Non-rank-five cases keep the original code path and its identical order.
s=s.replace('    code(code,0);','    if(fastRank5){code(code,0);}else{\n'+piece[i:]+ '    }',1)
if sys.argv[3:]:
    first=" int min_first=argc>4?atoi(argv[4]):-100,max_first=argc>5?atoi(argv[5]):100;"
    choice="    if(!k){a=max(a,(I)min_first);b=min(b,(I)max_first);}"
    assert s.count(first)==s.count(choice)==1
    s=s.replace(first,first+"\n int min_second=argc>6?atoi(argv[6]):-100,max_second=argc>7?atoi(argv[7]):100;")
    s=s.replace(choice,choice+"\n    if(k==1){a=max(a,(I)min_second);b=min(b,(I)max_second);}")
q.write_text(s)
