#include <algorithm>
#include <array>
#include <cassert>
#include <climits>
#include <functional>
#include <iostream>
#include <string>
#include <sstream>
#include <tuple>
#include <utility>
#include <vector>
using namespace std;
using ll=long long;
using G=vector<pair<int,int>>;
using HG=pair<int,G>;
int H=122,L=172,C,Z;
ll fl(ll x,ll y){ll r=x/y;return r-((x<0)&&(x%y!=0));}
vector<HG> hist(vector<int> ds,int N,int lo,int hi){
 vector<HG> ans; vector<int> ex;for(int d:ds)if(d!=lo&&d!=hi)ex.push_back(d);
 G g;
 function<void(int,int,int,int)> go=[&](int i,int left,int sum,int cost){
  if(i==(int)ex.size()){
   int r=sum-lo*left;if(r<0||r>2*left||(r&1))return;
   G h=g;if(left-r/2)h.push_back({lo,left-r/2});if(r/2)h.push_back({hi,r/2});
   sort(h.begin(),h.end());ans.push_back({cost,h});return;
  }
  int k=ex[i],e=(k-lo)*(k-hi);
  for(int n=0;n<=min(left,(Z/7-cost)/e);n++){
   if(n)g.push_back({k,n});go(i+1,left-n,sum-k*n,cost+e*n);if(n)g.pop_back();
  }
 };
 go(0,N,C,0);return ans;
}
pair<int,int> ext(int m,int k,const G& g,bool sh,bool th,int deg){
 if(!deg)return {0,0};
 array<pair<int,int>,16> data; int D=0;
 for(auto [t,n]:g){
  int kd=sh?(th?26-t:t):(th?t:25-t);
  int cap=n*min(m-(sh==th&&t==k),kd);
  data[D++]={t,cap};
 }
 auto fill=[&](bool flip){
  int r=m*deg,w=0;
  for(int i=0;i<D;i++){
   auto [t,n]=data[flip?D-1-i:i];int v=min(r,n);
   w+=t*v;r-=v;if(!r)break;
  }
  return r?-1:w;
 };
 return {fill(false),fill(true)};
}
struct Int{int m,lo,hi;};
struct Ints{
 array<Int,16> data;
 int n=0;
 bool empty()const{return n==0;}
 const Int*begin()const{return data.data();}
 const Int*end()const{return data.data()+n;}
};
Ints inter(const G&A,const G&B,bool s){
 Ints I;
 for(auto [k,m]:A){
  auto [l,u]=ext(m,k,s?A:B,s,true,s?26-k:k);
  auto [v,w]=ext(m,k,s?B:A,s,false,s?k:25-k);
  if(l<0||v<0)return {};
  int bias=m*(s?49-5*k:-35+6*k);
  int a=fl(bias-u+v-m+1,2),b=fl(bias-l+w-m,2);
  if(a>b)return {};I.data[I.n++]={m,a,b};
 }
 return I;
}
ll score(const Ints& G,ll target){
 if(G.empty())return -1;
 ll slo=0,shi=0,l=LLONG_MAX,r=LLONG_MIN;
 for(auto [m,a,b]:G){slo+=a;shi+=b;l=min(l,fl(a,m)-1);r=max(r,fl(b+m-1,m)+1);}
 if(target<slo||target>shi)return -1;
 ll value=0;
 auto square=[](ll a){return a*a;};
 auto grp=[&](int m,ll x){ll j=fl(x,m),r=x-j*m;return (m-r)*square(14*j+8)+r*square(14*j+22);};
 if(target==shi){for(auto [m,a,b]:G)value+=grp(m,b);return value;}
 while(l+1<r){
  ll j=fl(l+r,2),sum=0;for(auto [m,a,b]:G)sum+=min<ll>(b,max<ll>(a,j*m));
  if(sum<=target)l=j;else r=j;
 }
 ll sum=0;
 for(auto [m,a,b]:G){ll x=min<ll>(b,max<ll>(a,l*m));sum+=x;value+=grp(m,x);}
 return value+(target-sum)*(square(14*l+22)-square(14*l+8));
}
pair<ll,ll> edge(const G&A,const G&B,int E){
 ll M=58*C-59732+E,T=52*M-735*C+6*H*L;
 ll E4=T-54*M+729*C;assert(E4%4==0);
 array<tuple<bool,int,int,int>,18> g; int Ng=0;
 for(auto [k,n]:A)g[Ng++]={true,k,n,(k-16)/2};
 for(auto [k,n]:B)g[Ng++]={false,k,n,(11-k)/2};
 ll diag=0,ub=0;
 for(int it=0;it<Ng;it++){auto [h,k,n,z]=g[it];
  diag+=n*(25+h)*z*z;
  for(int t=0;t<2;t++){
   int size=h?(t?26-k:k):(t?k:25-k);
   array<pair<int,int>,18> v;int nv=0;
   for(int jt=0;jt<Ng;jt++){auto [j,w,m,y]=g[jt];if(j==bool(t)&&z*y>0)v[nv++]={z*y,m-(j==h&&w==k)};}
   sort(v.data(),v.data()+nv,greater<pair<int,int>>());
   for(int jt=0;jt<nv;jt++){auto [w,m]=v[jt];int a=min(size,m);ub+=n*a*w;size-=a;}
  }
 }
 return {diag-E4/4,ub};
}
void pg(const G&G0){
 cout<<"(";for(int i=0;i<(int)G0.size();i++){if(i)cout<<", ";cout<<"("<<G0[i].first<<", "<<G0[i].second<<")";}
 if(G0.size()==1)cout<<",";cout<<")";
}
int main(int ac,char**av){
 C=stoi(av[1]);Z=376156-189*C;
 vector<int>d;for(int k=1;k<=25;k+=2)d.push_back(k);
 auto A=hist({14,16,18,20},H,16,18),B=hist(d,L,11,13);sort(B.begin(),B.end());
 ll n=0,nL=0,nS=0,ming=LLONG_MAX;
 ostringstream summary;
 size_t begin=0,end=A.size();
 if(ac>2){
  size_t k=stoull(av[2]),p=stoull(av[3]); assert(k<p&&p>0);
  vector<ll> prefix(A.size()+1);
  for(size_t i=0;i<A.size();i++){
   int cap=Z/7-A[i].first;
   auto j=upper_bound(B.begin(),B.end(),cap,[](int x,const HG& y){return x<y.first;});
   prefix[i+1]=prefix[i]+(j-B.begin());
  }
  auto split=[&](size_t k){return size_t(lower_bound(prefix.begin(),prefix.end(),prefix.back()*k/p)-prefix.begin());};
  begin=k?split(k):0;
  end=k+1==p?A.size():split(k+1);
 }
 for(size_t i=begin;i<end;i++){auto &[e,a]=A[i];for(auto&[f,b]:B){
  int z=Z-7*(e+f);if(z<0)break;n++;
  ll uh=(-z-122)/7,ul=(z-172)/7;
  assert(7*uh==-z-122&&7*ul==z-172&&(uh-H)%2==0&&(ul-L)%2==0);
  ll x=score(inter(a,b,true),(uh-H)/2);if(x<0)continue;
  ll y=score(inter(b,a,false),(ul-L)/2);if(y<0)continue;
  ll gap=x+y-882LL*z;ming=min(ming,gap);
  if(gap>0)continue;nL++;
  auto [req,cap]=edge(a,b,e+f);if(req>cap)continue;
  nS++;cout<<"(";pg(a);cout<<", ";pg(b);cout<<", "<<gap<<", ("<<req<<", "<<cap<<"))\n";
 }
 }cerr<<C<<" "<<n<<" "<<nS<<" "<<ming<<" lattice "<<nL<<"\n";
}
