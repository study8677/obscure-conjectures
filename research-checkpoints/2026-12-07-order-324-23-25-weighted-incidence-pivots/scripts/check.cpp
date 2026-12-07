#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
int a,b,p,N,k,L,dmax,emax;
int seen=0;
bool force13(int a,int b){
 long long v=a+b;if(v<33)return false;
 long long D=12*v-a*b;
 long long z4=v-4*a,z3=v-3*a;
 long long r4=16*D-z4*z4,r3=(v+9)*D-z3*z3;
 long long u=(v-12)*D+z4*z3;
 return r4<0||r3<0||(u>0&&u*u>r4*r3);
}
bool adj[18][18];
array<int,12> ds;
int choose2(int x){return x*(x-1)/2;}
int cap(int v,int k){int t=v>=26?13:14; return t<k&&k<=17?k:k>=t?t:t-1;}
bool can_degree(int d,int j){
 return (a+b<33||d!=15)&&(d<L||(d<=j&&(d<L+10||d==j)));
}
int cost(int d,int j,int l){
 if(d<L)return l*(d-1);
 if(!can_degree(d,j))return -100000;
 int u=min(d-1,L-1);
 int c=l*u+min(l,j-d)*(min(d-1,9)-u);
 if(a+b>=33&&d>=14)c=min(c,2*l+min(l,(d-1)/3));
 return c;
}
bool edge(int d,int e){
 int h=d+e-2,l=25-h;
 return l>=0&&d*e<=145&&choose2(d-1)+choose2(e-1)+cost(d,k,l)+cost(e,27-k,l)+choose2(l)>=156+h;
}
bool mixing(int n,const vector<int>&avail,const array<int,18>&capacity){
 for(int x:avail){
  if(N==b*x&&n<=b*capacity[x])return true;
  if(N>=b*x)for(int y:avail)if(y>x&&N<=b*y){
   if(n*(y-x)<=(b*y-N)*capacity[x]+(N-b*x)*capacity[y])return true;
  }
 }
 return false;
}
using Row=pair<int,array<int,18>>;
long long nodes=0;
int JL,ZL,extraL;
bool modebound(int J,int Z,int H,int E){
 return J<=p && (Z==0||p>J) && 9*max(0,J+Z-p)<=E;
}
array<int,18> yy{};
int missing;
array<int,18> reserve_left{};
struct Bin{int degree,count,need;bool joined;};
bool flow_test(const vector<Bin>&X,const vector<Bin>&Y){
 // Exact aggregate max flow; capacities are numbers of possible distinct edges.
 int l=int(X.size()),r=int(Y.size()),sink=l+r+1,n=sink+1;
 int f[48][48]={};
 assert(n<=48);
 int target=0, total=0;
 for(int i=0;i<l;i++){f[0][i+1]=X[i].count*X[i].need;target+=f[0][i+1];}
 for(int j=0;j<r;j++){f[l+j+1][sink]=Y[j].count*Y[j].need;total+=f[l+j+1][sink];}
 if(total!=target)return false;
 for(int i=0;i<l;i++)for(int j=0;j<r;j++)if(adj[X[i].degree][Y[j].degree])
  f[i+1][l+j+1]=X[i].count*Y[j].count;
 while(target){
  int par[48],q[48];fill(par,par+n,-1);par[0]=0;q[0]=0;
  int k=0,h=1;
  while(k<h&&par[sink]<0){int x=q[k++];for(int j=0;j<n;j++)if(par[j]<0&&f[x][j]){
    par[j]=x;q[h++]=j;
  }}
  if(par[sink]<0)return false;
  int w=target;
  for(int x=sink;x;x=par[x])w=min(w,f[par[x]][x]);
  for(int x=sink;x;x=par[x]){f[par[x]][x]-=w;f[x][par[x]]+=w;}
  target-=w;
 }
 return true;
}
bool aggregate_twin(int e,bool left){
 int rows=left?b:a,cols=left?a:b;
 int x=9*rows-N,y=9*cols-N+63*(9-e);
 long long z=N-9*e;
 return x>=0&&y>=0&&z*z<=1LL*x*y;
}
bool aggregate_high(const array<int,18>&n,int rows,int cols){
 long long D=0,weight=0;
 int j=0;
 for(int d=10;d<18;d++)if(n[d]){
  j+=n[d];D+=1LL*d*n[d];weight+=1LL*(420/(d-9))*d*d*n[d];
 }
 if(j!=p)return true;
 long long x=9LL*(rows-j)-(N-D),y=420LL*(9*cols-N)+weight,z=N-D;
 return x>=0&&y>=0&&420*z*z<=x*y;
}
vector<vector<Bin>> alternatives(const array<int,18>&n,const array<int,18>&reserved,
                     int mine,int other,int available,bool left){
 vector<vector<Bin>> ans;
 vector<Bin> V;
 int hd=0;for(int d=10;d<18;d++)if(n[d])hd=d;
 auto go=[&](auto&& self,int d,int slots)->void{
  if(slots<0)return;
  if(d==18){if(!slots)ans.push_back(V);return;}
  if(d==9||!n[d]){self(self,d+1,slots);return;}
  int q=n[d],u=d-reserved[d];
  int lo=u>available?q:0,hi=q;
  if(!other||u<other||!(left?adj[d][9]:adj[9][d])||u-other>available)hi=0;
  if(other&&d>=10)lo=q;
  if(other&&hd&&d<10&&d+hd>17)hi=0;
  if(other&&!aggregate_twin(d,left))hi=0; // when one mode is saturated the opposite degree-nine sites must meet this site.
  for(int x=lo;x<=min(hi,slots);x++){
   if(x)V.push_back({d,x,u-other,true});
   if(q-x)V.push_back({d,q-x,u,false});
   self(self,d+1,slots-x);
   if(q-x)V.pop_back();
   if(x)V.pop_back();
  }
 };
 go(go,1,other?9-mine:0);
 return ans;
}
bool residual_bound(const vector<Bin>&X,const vector<Bin>&Y,bool left){
 constexpr int SCALE=840;
 for(auto x:X){
  int chosen=0,cost=0;
  vector<pair<int,int>> additions,subtractions;
  for(auto y:Y){
   assert(y.degree<=8&&x.degree<=8);
   bool template_edge=x.joined&&y.joined;
   bool allowed=left?adj[x.degree][y.degree]:adj[y.degree][x.degree];
   int weight=SCALE/(9-y.degree);
   if(template_edge&&allowed){chosen+=y.count;subtractions.emplace_back(weight,y.count);}
   if(template_edge&&!allowed)cost+=weight*y.count;
   if(!template_edge&&allowed)additions.emplace_back(weight,y.count);
  }
  int diff=x.need-chosen;
  auto &cand=diff<0?subtractions:additions;
  diff=abs(diff);
  sort(cand.begin(),cand.end());
  for(auto [w,n]:cand){int t=min(n,diff);cost+=w*t;diff-=t;}
  if(diff||cost>SCALE*(9-x.degree))return false;
 }
 return true;
}
bool twins(int q){
 if(!ZL&&!q)return true;
 if(ZL&&q&&(!adj[9][9]||!aggregate_twin(9,true)||!aggregate_twin(9,false)))return false;
 array<int,18>X{},Z0{};
 for(int i=0;i<a;i++)++X[ds[i]];
 auto P=alternatives(X,reserve_left,ZL,q,b-missing-q,true);
 auto Q=alternatives(yy,Z0,q,ZL,a-ZL,false);
 for(auto &A:P)for(auto &B:Q){
  auto energy=[](const vector<Bin>&U,const vector<Bin>&V,bool all){
   int available=0,joined=0;
   long long used=0;
   for(auto u:U){available+=(9-u.degree)*u.count;joined+=u.joined?u.count:0;}
   for(auto v:V)if(all||!v.joined){
    if(v.degree>=9)return false;
    int w=v.need-(v.joined?joined:0);
    used+=840LL/(9-v.degree)*w*w*v.count;
   }
   return used<=840LL*available;
  };
  if(ZL&&!energy(A,B,q!=0))continue;
  if(q&&!energy(B,A,ZL!=0))continue;
  if(q&&ZL&&(!residual_bound(A,B,true)||!residual_bound(B,A,false)))continue;
  if(flow_test(A,B))return true;
 }
 return false;
}
bool heavy16(){
 int H=0;
 for(int i=0;i<a;i++)H+=ds[i]==16;
 if(!H)return true;
 assert(H<=11);
 struct Class{int lo,hi,count;};
 vector<Class> V;
 array<int,12> remain{};
 fill(remain.begin(),remain.begin()+H,16);
 vector<int> options;
 for(int m=1;m<(1<<H);m++)if(__builtin_popcount((unsigned)m)<=3)options.push_back(m);
 vector<int> amt(1<<H);
 int mass=b-missing;
 auto match=[&](int used){
  if(used>mass)return false;
  vector<Class>T=V;
  if(used<mass)T.push_back({1,a-H,mass-used});
  for(int d=1;d<=emax;d++)for(int u=0;u<yy[d];u++){
   int best=-1;
   for(int j=0;j<(int)T.size();j++)if(T[j].count&&T[j].lo<=d&&d<=T[j].hi&&
          (best<0||T[j].hi<T[best].hi))best=j;
   if(best<0)return false;
   --T[best].count;
  }
  return all_of(T.begin(),T.end(),[](Class x){return x.count==0;});
 };
 auto search=[&](auto&& self,int used)->bool{
  if(used>mass)return false;
  int first=0;while(first<H&&!remain[first])++first;
  if(first==H)return match(used);
  for(int m:options)if((m&(1<<first))&&!amt[m]){
   int bits=__builtin_popcount((unsigned)m);
   for(int n:{7,8,9,16}){
    int maxe=n<16?n-6:(L==4&&bits>1?2:3);
    if(bits>maxe||used+n>mass)continue;
    bool ok=true;
    for(int i=0;i<H;i++)if(m&(1<<i)){
     int r=remain[i]-n;
     if(r!=0&&r!=7&&r!=8&&r!=9){ok=false;break;}
    }
    if(!ok)continue;
    amt[m]=n;V.push_back({bits,min(maxe,emax),n});
    for(int i=0;i<H;i++)if(m&(1<<i))remain[i]-=n;
    bool valid=self(self,used+n);
    for(int i=0;i<H;i++)if(m&(1<<i))remain[i]+=n;
    V.pop_back();amt[m]=0;
    if(valid)return true;
   }
  }
  return false;
 };
 return search(search,0);
}
bool high_twin(const array<int,18>&X,const array<int,18>&Y,bool left){
 const int q=X[9], a0=left?a:b,b0=left?b:a;
 vector<int> H;
 for(int d=10;d<18;d++)for(int i=0;i<X[d];i++)H.push_back(d);
 int j=H.size();
 if(p<2||!q||j+1!=p)return true;
 constexpr long long s=420;
 int D=0;for(int d:H)D+=d;
 long long x=9*(a0-j)-N+D;
 if(x<0)return false;
 int possible=0;
 for(int e=1;e<18;e++)if(Y[e]){
  bool ok=false;
  if(e>=q&&(left?adj[9][e]:adj[e][9])){
   for(int m=0;m<(1<<j)&&!ok;m++){
    int z=__builtin_popcount(unsigned(m));
    if(e-q-z<0||e-q-z>a0-j-q)continue;
    bool fit=true;
    long long y=s*(9*b0-N+63*(9-e));
    for(int i=0;i<j;i++){
     int d=H[i],t=(m>>i)&1;
     if(t&&!(left?adj[d][e]:adj[e][d])){fit=false;break;}
     y+=(s/(d-9))*(d-9*t)*(d-9*t);
    }
    long long cross=N-D-9*(e-z);
    if(fit&&y>=0&&s*cross*cross<=x*y)ok=true;
   }
  }
  if(ok)possible+=Y[e];
  else if(e>a0-q)return false;
 }
 return possible>=9;
}
bool patterns(const array<int,18>&X,const array<int,18>&Y,bool left){
 int q=X[9],a0=left?a:b,b0=left?b:a,j=0;
 for(int e=10;e<18;e++)j+=X[e];
 int r=p-j;
 if(!q||r<1||r>2)return true;
 int live=0;
 vector<int> ds0;
 for(int e=1;e<18;e++)if(Y[e]){live+=Y[e];ds0.push_back(e);}
 auto allowed=[&](int e,int n){return e>=n&&e-n<=a0-q&&(n==0||(left?adj[9][e]:adj[e][9]));};
 int optional=0,must=0;
 bool one=true;
 for(int e:ds0){
  bool in=allowed(e,q),out=allowed(e,0);
  if(!in&&!out){one=false;break;}
  if(in)optional+=Y[e];
  if(!out)must+=Y[e];
 }
 if(one&&must<=9&&optional>=9)return true;
 if(r<2||q<2)return false;
 int s=ds0.size();
 auto assign=[&](const array<int,4>&need,const array<unsigned,4>&allow){
  for(int t=1;t<16;t++){
   int value=0;unsigned mask=0;
   for(int k=0;k<4;k++)if(t&(1<<k)){value+=need[k];mask|=allow[k];}
   int count=0;
   for(int i=0;i<s;i++)if((mask>>i)&1)count+=Y[ds0[i]];
   if(count<value)return false;
  }
  return true;
 };
 for(int k=1;k<=q/2;k++){
  array<unsigned,4>A{};
  for(int i=0;i<s;i++){
   int e=ds0[i];
   for(int f=0;f<4;f++){
    int w=((f&1)?k:0)+((f&2)?q-k:0);
    if(allowed(e,w))A[f]|=1u<<i;
   }
  }
  if(!A[1]||!A[2])continue;
  for(int t=max(0,18-live);t<=8;t++){
   array<int,4>Nc={live-18+t,9-t,9-t,t};
   if(!assign(Nc,A))continue;
   if(j||p!=2)return true;
   long long x=9*a0-N;
   if(x<0)continue;
   vector<unsigned> good(s);
   for(int u=0;u<s;u++)if((A[1]>>u)&1)for(int v=0;v<s;v++)if((A[2]>>v)&1){
    int sum=ds0[u]+ds0[v];
    long long y=9*b0-N+63*(18-sum),z=N-9*sum;
    if(y>=0&&z*z<=x*y)good[u]|=1u<<v;
   }
   for(unsigned m=A[1];m;m=(m-1)&A[1]){
    auto B=A;B[1]=m;
    for(int u=0;u<s;u++)if((m>>u)&1)B[2]&=good[u];
    if(B[2]&&assign(Nc,B))return true;
   }
  }
 }
 return false;
}
bool marks(const array<int,18>&U,const array<int,18>&V,bool left){
 int ku=left?k:27-k,kv=27-ku;
 int sz=left?a:b;
 // Low gauges cannot repeat a forced full-support negative mark.
 if(V[L-1]&&kv<L-2)return false;
 if(sz==L-1&&kv<L-1&&V[L-1]>1)return false;

 int unsafe=0,credits=0;
 for(int d=1;d<18;d++)if(U[d]){
  if(d<L){unsafe+=U[d];continue;}
  int n=d,spent=0;
  for(int e=1;e<18;e++)if(left?adj[d][e]:adj[e][d]){
   int q=min(n,V[e]);n-=q;spent+=q*max(0,e-kv);
  }
  if(n||spent>(L-1)*(ku-d))return false;
  credits+=(L-1)*(ku-d)*U[d];
 }
 int cost=0;
 for(int e=1;e<18;e++){
  int out=0;
  for(int d=1;d<L;d++)if(left?adj[d][e]:adj[e][d])out+=U[d];
  cost+=V[e]*max(0,e-kv)*max(0,e-out);
 }
 return cost<=credits;
}
bool rank_one_incidence(const array<int,18>&X,const array<int,18>&Y,bool left){
 if(p!=1)return true;
 int d=0,j=0;
 for(int u=10;u<18;u++)if(X[u]){d=u;j+=X[u];}
 if(j!=1)return true;
 int aa=left?a:b;
 if(aa>8)return true;
 int slots=d-(left?reserve_left[d]:0);
 long long startB=0,startH=840*(d-9)+(left?105*reserve_left[d]:0);
 for(int e=1;e<9;e++)startB+=840LL/(9-e)*Y[e]*e*e;
 // Removed leaves have no effect on C; each remaining prescribed leaf was owned by a nonhigh first-side site.
 if(left)startB+=105LL*(missing-reserve_left[d]);
 long long totaldef=840LL*(9*(aa-1)-(N-d));
 auto go=[&](auto&& self,int e,int rem,long long B,long long C,long long H)->bool{
  if(rem<0)return false;
  if(e==9)return rem==0&&(B-totaldef)*H<=C*C;
  int cap=min(rem,Y[e]);
  if(!(left?adj[d][e]:adj[e][d]))cap=0;
  int w=840/(9-e);
  for(int t=0;t<=cap;t++)if(self(self,e+1,rem-t,B-1LL*t*w*(2*e-1),C+1LL*t*w*(e-1),H+1LL*t*w))return true;
  return false;
 };
 return go(go,1,slots,startB,0,startH);
}
bool rank_two_incidence(const array<int,18>&X,const array<int,18>&Y){
 if(p!=2||a>8)return true;
 vector<int> D;
 for(int d=10;d<18;d++)for(int j=0;j<X[d];j++)D.push_back(d);
 if(D.size()!=2)return true;
 int d0=D[0],d1=D[1],r0=reserve_left[d0],r1=reserve_left[d1];
 // Equal degrees reserve the same amount at each site; do not count the same prescribed leaf twice.
 int rem0=d0-r0,rem1=d1-r1;
 long long def=840LL*(9*(a-2)-(N-d0-d1));
 struct Quad{long long B,C0,C1,H0,H1,H01;};
 Quad init{105LL*(missing-r0-r1),0,0,840LL*(d0-9)+105*r0,840LL*(d1-9)+105*r1,0};
 auto pass=[&](const Quad&q){
  long long det=q.H0*q.H1-q.H01*q.H01;
  return (q.B-def)*det<=q.C0*q.C0*q.H1+q.C1*q.C1*q.H0-2*q.C0*q.C1*q.H01;
 };
 auto go=[&](auto&& self,int e,int r,int s,Quad f)->bool{
  if(r<0||s<0)return false;
  if(e==1){
   if(r+s>Y[1]||(r&&!adj[d0][1])||(s&&!adj[d1][1]))return false;
   f.B+=105LL*(Y[1]-r-s);f.H0+=105LL*r;f.H1+=105LL*s;
   return pass(f);
  }
  if(!Y[e])return self(self,e-1,r,s,f);
  int n=Y[e],w=840/(9-e);
  auto allowed=[&](int m){
   int z=__builtin_popcount(unsigned(m));
   return z<=e&&e-z<=a-2&&(!(m&1)||adj[d0][e])&&(!(m&2)||adj[d1][e]);
  };
  int b3=allowed(3)?min({n,r,s}):0;
  for(int both=0;both<=b3;both++){
   int b1=allowed(1)?min(n-both,r-both):0;
   for(int x=0;x<=b1;x++){
    int b2=allowed(2)?min(n-both-x,s-both):0;
    for(int y=0;y<=b2;y++){
     int none=n-both-x-y;
     if(none&&!allowed(0))continue;
     Quad g=f;
     g.B+=1LL*w*(none*e*e+(x+y)*(e-1)*(e-1)+both*(e-2)*(e-2));
     g.C0+=1LL*w*(x*(e-1)+both*(e-2));g.C1+=1LL*w*(y*(e-1)+both*(e-2));
     g.H0+=1LL*w*(x+both);g.H1+=1LL*w*(y+both);g.H01+=1LL*w*both;
     if(self(self,e-1,r-x-both,s-y-both,g))return true;
    }
   }
  }
  return false;
 };
 return go(go,min(a,8),rem0,rem1,init);
}
bool both(int J,int Z){
 constexpr long long SCALE=420;
 // Check the high-degree principal block after normalization.
 if(J+JL>p){
  long long cap=0;
  for(int i=0;i<a;i++)if(ds[i]>=10)
   for(int e=10;e<=emax;e++)if(adj[ds[i]][e]) cap+=(SCALE/(ds[i]-9))*(SCALE/(e-9))*yy[e];
  if(cap<(J+JL-p)*SCALE*SCALE)return false;
 }
 if(J==p){
  if(!aggregate_high(yy,b,a))return false;
  for(int i=0;i<a;i++)if(ds[i]>=9){
   long long cap=0;
   for(int e=10;e<=emax;e++)if(adj[ds[i]][e])cap+=(SCALE/(e-9))*yy[e];
   if(cap<=SCALE*(ds[i]-9))return false;
  }
 }
 if(p==1){
  if(ZL&&Z&&!adj[9][9])return false;
  if(ZL){
   int mass=0;
   for(int e=max(1,ZL);e<=emax;e++)if(adj[9][e])mass+=yy[e];
   mass+=missing&&adj[9][1]&&ZL<=1?missing:0;
   if(mass<9)return false;
  }
  if(Z){
   int mass=0;
   for(int i=0;i<a;i++)mass+=ds[i]>=Z&&adj[ds[i]][9];
   if(mass<9)return false;
  }
  if(!twins(Z))return false;
 }
 array<int,18> X{};for(int i=0;i<a;i++)++X[ds[i]];
 auto Y=yy;Y[1]+=missing;
 return heavy16()&&high_twin(X,yy,true)&&high_twin(yy,X,false)&&patterns(X,yy,true)&&patterns(yy,X,false)&&marks(X,Y,true)&&marks(Y,X,false)&&rank_one_incidence(X,yy,true)&&rank_one_incidence(Y,X,false)&&rank_two_incidence(X,yy);
}
bool hist(int i,int B,int E,int J,int Z,int H,int HR,int XR,const vector<int>&avail,vector<Row>&rows){
 ++nodes;
 if(J>p)return false;
 if(!B){
  if(E||any_of(rows.begin(),rows.end(),[](const Row&r){return r.first>0;}))return false;
  return modebound(J,Z,0,N-a)&&modebound(JL,ZL,0,N-b)&&both(J,Z);
 }
 if(i<0||E<B*avail.front()||E>B*avail[i])return false;
 for(auto &r:rows)if(r.first>0){
  bool poss=false;
  for(int u=0;u<=i&&!poss;u++){
   int x=avail[u];
   if(E==B*x&&r.first<=B*r.second[x]){poss=true;break;}
   if(E>=B*x)for(int v=u+1;v<=i;v++){
    int y=avail[v];
    if(E<=B*y&&r.first*(y-x)<=(B*y-E)*r.second[x]+(E-B*x)*r.second[y]){poss=true;break;}
   }
  }
  if(!poss)return false;
 }
 int e=avail[i];
 if(!i){
  if(E!=B*e)return false;
  for(auto&r:rows)if(r.first>B*r.second[e])return false;
  if(e>=10)J+=B;if(e==9)Z+=B;
  if(e>=9){HR+=B;XR+=(e-1)*B;}
  yy[e]=B;
  bool pass=modebound(J,Z,0,N-a)&&modebound(JL,ZL,0,N-b)&&both(J,Z);
  yy[e]=0;
  return pass;
 }
 int minQ=max(0,(E-B*avail[i-1]+e-avail[i-1]-1)/(e-avail[i-1]));
 int maxQ=min(B,(E-B*avail.front())/(e-avail.front()));
 if(e>=10)maxQ=min(maxQ,p-J);
 for(int q=minQ;q<=maxQ;q++){
  for(auto&r:rows)r.first-=q*r.second[e];
  yy[e]=q;bool yes=hist(i-1,B-q,E-e*q,J+(e>=10?q:0),Z+(e==9?q:0),H,HR+(e>=9?q:0),XR+(e>=9?q*(e-1):0),avail,rows);
  for(auto&r:rows)r.first+=q*r.second[e];
  yy[e]=0;if(yes)return true;
 }
 return false;
}
bool test(){
 ++seen;
 int J=0,Z=0,need=0; array<int,18> required{};
 for(int i=0;i<a;i++){
  int d=ds[i];J+=d>=10;Z+=d==9;
  int t=L+9;
  if(d==t){
   int v=a+b,d0=12*v-a*b,c=L*L*a*a;
   auto forbid=[&](int j){return ((L-4+j)*v-2*L*L)*d0+2*c>0;};
   auto maxmarks=[&](int n){
    if(n<L-1||((4-L)*v+L*L)*d0<c)return 0;
    if(forbid(0))return 1;
    if(forbid(1))return n/(L-1);
    if(forbid(2))return n*(n-1)/((L-1)*(L-2));
    return 103;
   };
   int n=0;while(n<=d&&maxmarks(n)<k-d)++n;
   if(n>d)return false;
   need+=n;required[d]=n;
  }
 }
 if(J>p||need>b)return false;
 if(J==p){array<int,18> X{};for(int i=0;i<a;i++)++X[ds[i]];if(!aggregate_high(X,a,b))return false;}
 if(a<=8&&J==p){
  bool has8=false,all17=true;
  for(int i=0;i<a;i++){has8|=ds[i]==8; if(ds[i]>=10&&ds[i]!=17)all17=false;}
  if(has8&&all17)return false;
 }
 if(!modebound(J,Z,0,N-b))return false;
 vector<int> avail;
 array<int,18> total{};
 for(int e=1;e<=emax;e++){
  int q=0;for(int i=0;i<a;i++)q+=adj[ds[i]][e];
  if(q>=e){
   if(J==p&&e>=9){
    int cap=0;
    for(int i=0;i<a;i++)if(ds[i]>=10&&adj[ds[i]][e])cap+=420/(ds[i]-9);
    if(cap<=420*(e-9))continue;
   }
   avail.push_back(e);total[e]=e;
  }
 }
 if(avail.empty()||N<b*avail.front()||N>b*avail.back()||(need&&avail.front()!=1))return false;
 if(need&&N>need+(b-need)*avail.back())return false;
 vector<int> deg,ct;
 for(int i=0;i<a;i++){
  if(i&&ds[i]==ds[i-1])++ct.back();
  else {deg.push_back(ds[i]);ct.push_back(1);}
 }
 vector<Row> rows;

 int U=(1<<deg.size())-1;
 for(int mask=1;mask<U;mask++){
  int demand=0;array<int,18> cv{};
  for(int j=0;j<(int)deg.size();j++)if((mask>>j)&1){
   demand+=deg[j]*ct[j];
   for(int e:avail)if(adj[deg[j]][e])cv[e]+=ct[j];
  }
  for(int e:avail)cv[e]=min(cv[e],e);
  if(!mixing(demand,avail,cv))return false;
  for(int j=0;j<(int)deg.size();j++)if((mask>>j)&1)demand-=ct[j]*required[deg[j]];
  rows.emplace_back(demand,cv);
 }
 // Equivalent duplicate capacity rows: keep the greatest demand first.
 sort(rows.begin(),rows.end(),[](const Row&x,const Row&y){return x.second!=y.second?x.second<y.second:x.first>y.first;});
 rows.erase(unique(rows.begin(),rows.end(),[](const Row&x,const Row&y){return x.second==y.second;}),rows.end());
 int H=0;JL=J;ZL=Z;extraL=0;missing=need;reserve_left=required;yy.fill(0);
 for(int i=0;i<a;i++)if(ds[i]>=9){++H;extraL+=ds[i]-1;}
 return hist(int(avail.size())-1,b-need,N-need,0,0,H,0,0,avail,rows);
}
bool part(int i,int n,int d,int J){
 if(i==a)return n==0&&test();
 if(J>p||n<(a-i)||n>(a-i)*d)return false;
 for(int j=min(d,n-(a-i-1));j>=(n+a-i-1)/(a-i);j--){
  if(!can_degree(j,k))continue;
  ds[i]=j;
  if(part(i+1,n-j,j,J+(j>=10)))return true;
 }
 return false;
}
int main(){
 int q=0;
 while(cin>>a>>b>>p>>N>>k){
  assert(2<=a&&a<=11&&a<=b&&a+b>=20&&a+b<=57);
  L=a+b>=26?4:5;dmax=min({force13(a,b)?13:16,b,cap(a+b,k)});emax=min({16,a,cap(a+b,27-k)});
  for(int i=1;i<=dmax;i++)for(int j=1;j<=emax;j++)adj[i][j]=edge(i,j);
  seen=0;nodes=0;
  const bool ok=part(0,N,dmax,0);
  cout<<a<<' '<<b<<' '<<p<<' '<<N<<' '<<k<<' '<<ok<<' '<<seen<<' '<<nodes<<'\n';
 }
}
