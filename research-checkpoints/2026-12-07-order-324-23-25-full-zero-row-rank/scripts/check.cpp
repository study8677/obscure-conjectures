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
 }
 return true;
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
 int H=0;JL=J;ZL=Z;extraL=0;missing=need;yy.fill(0);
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
