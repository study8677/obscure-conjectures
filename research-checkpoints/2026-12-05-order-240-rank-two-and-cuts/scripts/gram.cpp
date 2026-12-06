// Exact rational Gram basis and admissible code enumeration. All arithmetic integral.
#include <bits/stdc++.h>
using namespace std;using I=long long;
using V=array<I,6>;using M=array<V,6>;
I det(M g,int n){
 if(n==0)return 1;
 I prev=1;
 for(int j=0;j+1<n;j++){
  if(g[j][j]==0){
   int k=j+1;while(k<n&&!g[k][j])k++;if(k==n)return 0;
   swap(g[j],g[k]);for(int a=0;a<n;a++)g[j][a]=-g[j][a];
  }
  I p=g[j][j];
  for(int a=j+1;a<n;a++)for(int b=j+1;b<n;b++)
   g[a][b]=(g[a][b]*p-g[a][j]*g[j][b])/prev;
  prev=p;
 }
 return g[n-1][n-1];
}
I adj(const M&G,int n,int i,int j){
 M A{};for(int a=0,x=0;a<n;a++)if(a!=j){for(int b=0,y=0;b<n;b++)if(b!=i)A[x][y++]=G[a][b];x++;}
 return ((i+j)%2?-1:1)*det(A,n-1);
}
I cs(int n,int r){I a=1;for(int k=1;k<=r;k++)a=a*(n-k+1)/k;return a;}
I root(I x){I a=sqrtl(x);while((a+1)*(a+1)<=x)a++;while(a*a>x)a--;return a;}
struct C {int r,S,low,high,l,h,mod,off,e,f;int L[2][2];int basis;};
C get(string v){
 if(v=="220_30_31_4")return {4,2660,164,56,42,67,5,18,30,31,{{-33,-38},{-38,-43}},-1};
 if(v=="24-25")return {3,936,138,86,11,15,2,5,24,25,{{-5,-7},{-7,-9}},-1};
 if(v=="32-33")return {3,1768,186,38,23,27,2,9,32,33,{{-9,-11},{-11,-13}},-1};
 if(v=="37-38")return {4,640,44,180,5,13,1,5,37,38,{{-11,-12},{-12,-13}},-1};
 if(v=="39-40")return {4,936,48,176,12,18,1,6,39,40,{{-10,-11},{-11,-12}},-1};
 if(v=="225-27-28")return {3,1008,182,43,10,28,3,8,27,28,{{-20,-23},{-23,-26}},-1};
 if(v=="225-51-52")return {3,9800,48,177,111,136,5,54,51,52,{{-69,-74},{-74,-79}},1};
 if(v=="225-27-root5")return {4,2000,184,41,31,56,5,14,27,28,{{-29,-34},{-34,-39}},3};
 if(v=="225-27-root6")return {4,1008,126,99,10,28,3,8,27,28,{{-20,-23},{-23,-26}},2};
 if(v=="225-36-37")return {4,4250,121,104,64,89,5,26,36,37,{{-41,-46},{-46,-51}},2};
 if(v=="240-17-18-4")return {2,128,236,4,1,5,1,1,17,18,{{-3,-4},{-4,-5}},-1};
 if(v=="240-35-38-4")return {2,936,184,56,5,17,1,5,35,38,{{-5,-8},{-8,-11}},-1};
 if(v=="240-36-37-4")return {2,936,192,48,7,11,1,5,36,37,{{-7,-8},{-8,-9}},-1};
 if(v=="240-41-42-10")return {2,1360,164,76,5,25,2,11,41,42,{{-27,-29},{-29,-31}},-1};
 if(v=="240-44-50-3")return {2,5439,83,157,10,64,3,26,44,50,{{-26,-32},{-32,-50}},-1};
 if(v=="240-48-49-6")return {2,4692,12,228,22,40,3,26,48,49,{{-38,-41},{-41,-44}},-1};
 if(v=="240-53-54-12")return {2,3696,128,112,14,50,3,28,53,54,{{-58,-61},{-61,-64}},-1};
 if(v=="240-54-57-2")return {2,5568,12,228,35,47,2,25,54,57,{{-25,-27},{-27,-33}},-1};
 if(v=="240-56-57-4")return {2,5152,122,118,39,47,2,25,56,57,{{-29,-31},{-31,-33}},-1};
 if(v=="240-57-58-12")return {2,1536,124,116,7,19,1,11,57,58,{{-21,-22},{-22,-23}},-1};
 if(v=="240-59-62-3")return {2,9516,184,56,73,100,3,44,59,62,{{-44,-50},{-50,-59}},-1};
 if(v=="240-65-68-4")return {2,7392,74,166,45,69,2,35,65,68,{{-35,-41},{-41,-47}},-1};
 if(v=="240-67-68-6")return {2,6912,228,12,57,69,2,35,67,68,{{-43,-45},{-45,-47}},-1};
 if(v=="240-69-70-8")return {2,3328,128,112,24,32,1,18,69,70,{{-24,-25},{-25,-26}},-1};
 if(v=="240-73-74-12")return {2,3072,28,212,15,27,1,19,73,74,{{-29,-30},{-30,-31}},-1};
 throw runtime_error(v);
}
int main(int argc,char**argv){
 if(argc<2)return 1;string label=argv[1];C c=get(label);int r=c.r;
 int min_cut=argc>2?atoi(argv[2]):0,max_cut=argc>3?atoi(argv[3]):r;
 int min_first=argc>4?atoi(argv[4]):-100,max_first=argc>5?atoi(argv[5]):100;
 int min_second=argc>6?atoi(argv[6]):-100,max_second=argc>7?atoi(argv[7]):100;
 int min_third=argc>8?atoi(argv[8]):-100,max_third=argc>9?atoi(argv[9]):100;
 I U=1;for(int i=0;i<r;i++)U*=c.h;
 vector<bool> sf(U+1,false);
 for(I x=1;x<=U;x++){
  I y=x,g=gcd(y,(I)c.S);
  while(g>1){y/=g;g=gcd(y,(I)c.S);}
  I k=root(y);sf[x]=k*k==y;
 }
 I top=1,base=c.S;
 for(int i=1;i<r;i++)top*=c.S;
 if(c.basis==0)base-=c.high*c.h;
 if(c.basis==1)base-=c.low*c.l;
 I bins=cs(c.low+c.high,r);
 if(c.basis==0)bins=cs(c.low,r);
 if(c.basis==1)bins=cs(c.high,r);
 if(c.basis==2){base=c.high*c.h-(r-2)*c.S;bins=2*(cs(c.high,r)+c.low*cs(c.high,r-1));}
 if(c.basis==3){base=c.low*c.l-(r-2)*c.S;bins=2*(cs(c.low,r)+c.high*cs(c.low,r-1));}
 I minD=(top*base+bins-1)/bins;
 int q[2]={c.l,c.h};
 auto mod=[&](I x){int a=x%c.mod;return a>=0?a:a+c.mod;};
 auto solve=[&](I x){return x+mod(-c.off-x);};
 vector<pair<int,int>> E;for(int j=1;j<r;j++)E.push_back({0,j});
 for(int j=2;j<r;j++)for(int i=1;i<j;i++)E.push_back({i,j});
 I found=0;
 for(int cut=min_cut;cut<=max_cut;cut++){
  if((c.basis==1&&cut)||(c.basis==0&&cut!=r)||(c.basis==2&&cut>1)||(c.basis==3&&cut<r-1))continue;
  V t{};M G{};
  for(int j=0;j<r;j++){t[j]=j>=cut;G[j][j]=q[t[j]];}
  vector<V> ps;V p{};iota(p.begin(),p.end(),0);
  do{bool ok=true;for(int j=0;j<r;j++)ok=ok&&t[p[j]]==t[j];if(ok)ps.push_back(p);}
  while(next_permutation(p.begin(),p.begin()+r));
  if(ps.empty())throw runtime_error("incomplete basis permutations");
  function<void(int)> visit=[&](int k){
   if(k<(int)E.size()){
    auto [i,j]=E[k];I a=c.L[t[i]][t[j]],b=root(q[t[i]]*q[t[j]]-1);
    if(!i&&j>1&&t[j]==t[j-1])a=max(a,G[i][j-1]);
    if(!k){a=max(a,(I)min_first);b=min(b,(I)max_first);}
    if(k==1){a=max(a,(I)min_second);b=min(b,(I)max_second);}
    if(k==2){a=max(a,(I)min_third);b=min(b,(I)max_third);}
    if(k && (cut==0||cut==r)) a=max(a,G[0][1]);
    for(I x=solve(a);x<=b;x+=c.mod){
     G[i][j]=G[j][i]=x;
     if(i==j-1&&j<r-1&&det(G,j+1)<=0)continue;
     visit(k+1);
    }
    return;
   }
   I D=det(G,r);
   if(D<minD||D>U||!sf[D])return;
   for(auto p:ps)for(auto [i,j]:E){
    if(G[p[i]][p[j]]<G[i][j])return;
    if(G[p[i]][p[j]]>G[i][j])break;
   }
   M A{};for(int i=0;i<r;i++)for(int j=i;j<r;j++)A[i][j]=A[j][i]=adj(G,r,i,j);
   const bool fastRank5 = true;
   array<M,6> partA{}; V partD{}; array<V,2> bounds{};
   for(int a=0;a<2;a++)for(int k=0;k<r;k++)bounds[a][k]=root((I)q[a]*q[t[k]]);
   if(fastRank5){
    for(int k=0;k<r-1;k++){
     partD[k]=det(G,k+1);
     if(partD[k]<=0)throw runtime_error("non-positive prefix minor");
     for(int i=0;i<=k;i++)for(int j=i;j<=k;j++)
      partA[k][i][j]=partA[k][j][i]=adj(G,k+1,i,j);
    }
   }
   V w{};vector<V> pool[2];
   for(int a=0;a<2;a++){
    auto accept=[&](I x){
     int k=r-1;
     if(x<c.L[a][t[k]]||x*x>(I)q[a]*q[t[k]]||mod(x+c.off)|| (a==t[k]&&x==q[a]))return;
     w[k]=x;
     for(int i=0;i<r;i++){
      bool bounded=(c.basis==-1)||(c.basis==a)||(c.basis==2&&(a||!cut||!t[i]))||(c.basis==3&&(!a||cut==r||t[i]));
      if(bounded){I u=0;for(int j=0;j<r;j++)u+=A[i][j]*w[j];if(abs(u)>D)return;}
     }
     pool[a].push_back(w);
    };
    auto div_floor=[](I a0,I b0){I q0=a0/b0;return q0-(a0%b0<0);};
    auto div_ceil=[](I a0,I b0){I q0=a0/b0;return q0+(a0%b0>0);};
    auto code=[&](auto&& self,int k)->void {
     if(k<0||k>=r||k>=6)throw runtime_error("prefix coordinate out of range");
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
    if(fastRank5){code(code,0);}else{
    function<void(int)> code=[&](int k){
     if(k==r-1){
      I aa=A[k][k],bb=0,cc=-q[a]*D;
      for(int i=0;i<k;i++){bb+=A[i][k]*w[i];for(int j=0;j<k;j++)cc+=A[i][j]*w[i]*w[j];}
      I disc=bb*bb-aa*cc;if(disc<0)return;
      I s=root(disc);if(s*s!=disc)return;
      if((-bb+s)%aa==0)accept((-bb+s)/aa);
      if(s&&(-bb-s)%aa==0)accept((-bb-s)/aa);
      return;
     }
     I z=root((I)q[a]*q[t[k]]);
     for(I x=solve(c.L[a][t[k]]);x<=z;x+=c.mod){
      if(a==t[k]&&x==q[a])continue;
      w[k]=x;code(k+1);
     }
    };
    code(0);
    }
    if(pool[a].empty()&&((!a&&!cut)||(a&&cut==r)))return;
   }
   ++found;
   for(int i=0;i<r;i++)for(int j=0;j<r;j++)cout<<G[i][j]<<' ';
   cout<<D<<' '<<cut<<' '<<pool[0].size()<<' '<<pool[1].size()<<' ';
   for(auto& P:pool)for(auto v:P)for(int j=0;j<r;j++)cout<<v[j]<<' ';
   cout<<'\n';
  };
  visit(0);
 }
 cerr<<label<<" min determinant "<<minD<<" bases "<<found<<'\n';
}
