#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
int a,b,p,N,k,L,dmax,emax;
int seen=0;
bool adj[18][18];
array<int,12> ds;
int choose2(int x){return x*(x-1)/2;}
int cap(int v,int k){int t=v>=26?13:14; return t<k&&k<=17?k:k>=t?t:t-1;}
bool can_degree(int d,int j){
 return d<L||(d<=j&&(d<L+10||d==j));
}
int cost(int d,int j,int l){
 if(d<L)return l*(d-1);
 if(!can_degree(d,j))return -100000;
 int u=min(d-1,L-1);
 return l*u+min(l,j-d)*(min(d-1,9)-u);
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
bool test(){
 ++seen;
 int J=0,Z=0,F=0,need=0;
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
   need+=n;
  }
 }
 if(J>p||need>b)return false;
 if(a<=8&&J==p){
  bool has8=false,all17=true;
  for(int i=0;i<a;i++){has8|=ds[i]==8; if(ds[i]>=10&&ds[i]!=17)all17=false;}
  if(has8&&all17)return false;
 }
 bool have_mode=false;
 for(int H=0;H<=min(b,(N-b)/8);H++){
  if(a<=8&&H)break;
  if((Z==0||p>J||H>=9)&&max(0,J+Z-p)*max(0,9-H)<=N-b-8*H){have_mode=true;break;}
 }
 if(!have_mode)return false;
 vector<int> avail;
 array<int,18> total{};
 for(int e=1;e<=emax;e++){
  int q=0;for(int i=0;i<a;i++)q+=adj[ds[i]][e];
  if(q>=e){avail.push_back(e);total[e]=e;}
 }
 if(avail.empty()||N<b*avail.front()||N>b*avail.back())return false;
 if(need&&N>need+(b-need)*avail.back())return false;
 vector<int> deg,ct;
 for(int i=0;i<a;i++){
  if(i&&ds[i]==ds[i-1])++ct.back();
  else {deg.push_back(ds[i]);ct.push_back(1);}
 }
 int U=(1<<deg.size())-1;
 for(int mask=1;mask<U;mask++){
  int demand=0;array<int,18> cv{};
  for(int j=0;j<(int)deg.size();j++)if((mask>>j)&1){
   demand+=deg[j]*ct[j];
   for(int e:avail)if(adj[deg[j]][e])cv[e]+=ct[j];
  }
  for(int e:avail)cv[e]=min(cv[e],e);
  if(!mixing(demand,avail,cv))return false;
 }
 return true;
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
  L=a+b>=26?4:5;dmax=min(b,cap(a+b,k));emax=min(a,cap(a+b,27-k));
  for(int i=1;i<=dmax;i++)for(int j=1;j<=emax;j++)adj[i][j]=edge(i,j);
  seen=0;
  const bool ok=part(0,N,dmax,0);
  cout<<a<<' '<<b<<' '<<p<<' '<<N<<' '<<k<<' '<<ok<<' '<<seen<<'\n';
 }
}
