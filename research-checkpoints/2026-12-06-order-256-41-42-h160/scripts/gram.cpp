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
 if(v=="243-22-24-2-200")return {2,400,43,200,0,4,1,2,22,24,{{-2,-3},{-3,-5}},1};
 if(v=="243-22-25-3-80")return {2,360,163,80,0,9,1,2,22,25,{{-2,-4},{-4,-7}},1};
 if(v=="243-22-25-3-120")return {3,360,123,120,0,9,1,2,22,25,{{-2,-4},{-4,-7}},1};
 if(v=="243-23-24-3-159")return {2,360,84,159,1,4,1,2,23,24,{{-3,-4},{-4,-5}},1};
 if(v=="243-31-32-1-119")return {2,910,124,119,7,8,1,4,31,32,{{-4,-4},{-4,-5}},1};
 if(v=="243-31-34-3-75")return {3,792,168,75,7,16,1,4,31,34,{{-4,-6},{-6,-9}},-1};
 if(v=="243-32-33-3-144")return {3,792,99,144,8,11,1,4,32,33,{{-5,-6},{-6,-7}},-1};
 if(v=="243-32-34-4-33")return {3,736,210,33,8,16,1,4,32,34,{{-5,-7},{-7,-9}},0};
 if(v=="243-37-38-9-55")return {2,5022,188,55,23,104,9,40,37,38,{{-103,-112},{-112,-121}},1};
 if(v=="243-40-43-3-102")return {3,4158,141,102,40,67,3,20,40,43,{{-20,-26},{-26,-35}},-1};
 if(v=="243-41-42-3-225")return {3,4158,18,225,43,52,3,20,41,42,{{-23,-26},{-26,-29}},1};
 if(v=="243-46-52-3-158")return {2,5967,85,158,14,68,3,28,46,52,{{-28,-34},{-34,-52}},1};
 if(v=="243-48-52-2-231")return {3,2236,12,231,20,28,1,10,48,52,{{-10,-11},{-11,-15}},1};
 if(v=="243-49-50-1-47")return {2,2332,196,47,19,20,1,10,49,50,{{-10,-10},{-10,-11}},0};
 if(v=="243-49-52-3-201")return {3,2142,42,201,19,28,1,10,49,52,{{-10,-12},{-12,-15}},1};
 if(v=="243-58-60-2-128")return {2,3172,115,128,24,28,1,14,58,60,{{-14,-15},{-15,-17}},1};
 if(v=="243-58-61-3-32")return {2,3060,211,32,24,33,1,14,58,61,{{-14,-16},{-16,-19}},0};
 if(v=="243-58-64-3-204")return {2,9639,39,204,34,88,3,44,58,64,{{-44,-50},{-50,-68}},1};
 if(v=="243-59-60-3-15")return {2,3060,228,15,25,28,1,14,59,60,{{-15,-16},{-16,-17}},0};
 if(v=="243-61-64-6-167")return {2,8640,76,167,34,88,3,44,61,64,{{-50,-59},{-59,-68}},1};
 if(v=="243-67-70-3-155")return {2,12420,88,155,85,112,3,56,67,70,{{-56,-62},{-62,-71}},1};
 if(v=="250-44-47-2-108")return {2,1824,142,108,12,18,1,8,44,47,{{-8,-9},{-9,-12}},1};
 if(v=="250-45-47-5-237")return {2,7425,13,237,12,62,5,38,45,47,{{-48,-58},{-58,-68}},1};
 if(v=="250-45-48-4-26")return {2,1656,224,26,12,24,1,8,45,48,{{-8,-11},{-11,-14}},0};
 if(v=="250-54-57-2-178")return {2,2784,72,178,18,24,1,12,54,57,{{-12,-13},{-13,-16}},1};
 if(v=="250-55-57-3-143")return {2,2679,107,143,18,24,1,12,55,57,{{-12,-14},{-14,-16}},1};
 if(v=="250-56-57-4-38")return {2,2576,212,38,20,24,1,12,56,57,{{-14,-15},{-15,-16}},0};
 if(v=="250-57-58-6-188")return {3,2376,62,188,24,30,1,12,57,58,{{-16,-17},{-17,-18}},1};
 if(v=="250-66-68-5-85")return {2,17875,165,85,126,176,5,84,66,68,{{-94,-104},{-104,-114}},0};
 if(v=="256-20-21-2-142")return {3,616,114,142,5,9,2,3,20,21,{{-3,-5},{-5,-7}},1};
 if(v=="256-33-34-8-28")return {2,3584,228,28,21,85,8,27,33,34,{{-75,-83},{-83,-91}},0};
 if(v=="256-38-39-4-238")return {3,4256,18,238,35,51,4,21,38,39,{{-29,-33},{-33,-37}},1};
 if(v=="256-41-42-8-52")return {3,1728,204,52,17,33,2,11,41,42,{{-23,-25},{-25,-27}},0};
 if(v=="256-45-46-8-60")return {3,4480,196,60,45,77,4,27,45,46,{{-51,-55},{-55,-59}},-1};
 if(v=="256-51-54-2-154")return {3,4968,102,154,51,63,2,21,51,54,{{-21,-23},{-23,-29}},-1};
 if(v=="256-53-54-8-124")return {3,13824,132,124,131,195,8,77,53,54,{{-125,-133},{-133,-141}},-1};
 if(v=="256-57-58-8-180")return {3,8320,76,180,75,107,4,45,57,58,{{-69,-73},{-73,-77}},1};
 if(v=="256-60-61-4-60")return {2,6000,196,60,45,53,2,27,60,61,{{-31,-33},{-33,-35}},0};
 if(v=="256-67-69-1-121")return {2,4473,135,121,34,36,1,18,67,69,{{-18,-18},{-18,-20}},0};
 if(v=="256-69-70-8-28")return {2,26624,228,28,201,265,8,135,69,70,{{-183,-191},{-191,-199}},0};
 if(v=="256-73-74-8-88")return {2,3808,168,88,27,35,1,19,73,74,{{-25,-26},{-26,-27}},0};
 if(v=="256-77-78-4-56")return {2,10336,200,56,79,87,2,45,77,78,{{-49,-51},{-51,-53}},0};
 if(v=="256-77-78-8-160")return {2,17280,96,160,115,147,4,85,77,78,{{-109,-113},{-113,-117}},1};
 if(v=="256-28-29-2-168")return {4,660,88,168,9,11,1,3,28,29,{{-3,-4},{-4,-5}},2};
 if(v=="256-41-42-8-160")return {4,1728,96,160,17,33,2,11,41,42,{{-23,-25},{-25,-27}},1};
 if(v=="256-45-46-4-144")return {4,3168,112,144,45,53,2,15,45,46,{{-19,-21},{-21,-23}},2};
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
