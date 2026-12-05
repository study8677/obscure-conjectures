// Exact orbit-free necessary checks on odd-order full-E8 high components.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <functional>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using V=array<int,8>;using M=uint32_t;
struct Rule{M b[2],a[2];int mult;};
int dot(V a,V b){return inner_product(a.begin(),a.end(),b.begin(),0);}
int main(int argc,char**argv){
 if(argc!=2)return 1;
 int m=stoi(argv[1]);if(m>=28||m<=0||m%2!=1)return 2;
 vector<pair<int,int>> pairs;vector<V> roots,p,q;
 V c{1,1,1,1,1,1,1,1};
 for(int i=0;i<8;i++)for(int j=i+1;j<8;j++){
  pairs.emplace_back(i,j);
  V v{};v[i]=v[j]=2;p.push_back(v);
  for(int k=0;k<8;k++)v[k]=1-v[k];q.push_back(v);
  for(int a:{-2,2})for(int b:{-2,2}){V w{};w[i]=a;w[j]=b;roots.push_back(w);}
 }
 for(int s=0;s<256;s++)if(popcount((M)s)%2==0){V v{};for(int i=0;i<8;i++)v[i]=(s>>i&1)?-1:1;roots.push_back(v);}
 vector<Rule> rules;
 for(V v:roots){
  Rule rr{};rr.mult=dot(c,v)==4?2:1;
  for(int k=0;k<28;k++)for(int s=0;s<2;s++){
   int d=dot(v,s?q[k]:p[k]);
   if(d!=0&&d!=4)rr.b[s]|=1u<<k;
   if(d==4)rr.a[s]|=1u<<k;
  }
  rules.push_back(rr);
 }
 M a[28]{};
 for(int i=0;i<28;i++)for(int j=0;j<28;j++)if(i!=j){
  auto [u,v]=pairs[i];auto [w,x]=pairs[j];
  if(u==w||u==x||v==w||v==x)a[i]|=1u<<j;
 }
 constexpr M all=(1u<<28)-1;
 long long count[5]{};
 function<void(int,int,M)> go=[&](int i,int k,M bad){
  if(k){
   for(int j=i;j<=28-k;j++)go(j+1,k-1,bad|(1u<<j));
   return;
  }
  M take=all^bad,sw=0;
  count[0]++;
  for(int j=0;j<28;j++)if((take>>j&1)&&popcount(a[j]&take)%2)sw|=1u<<j;
  M stay=take^sw;
  int need[28]{};
  for(int j=0;j<28;j++)if(take>>j&1){
   M oppos=(sw>>j&1)?stay:sw;
   int d=popcount((a[j]^oppos)&take);
   if(d!=10&&d!=12&&d!=14)return;
   need[j]=15-d;
  }
  count[1]++;
  int cap[28]{};M B[28]{};int vars=0;
  for(auto rr:rules)if(!(rr.b[0]&stay)&&!(rr.b[1]&sw)){
   M a=(rr.a[0]&stay)|(rr.a[1]&sw);
   if(!a||popcount(a)>14)continue;
   ++vars;
   for(M t=a;t;t&=t-1)cap[countr_zero(t)]+=rr.mult;
   for(int j=27;j>=0;j--)if(a>>j&1){if(!B[j]){B[j]=a;break;}a^=B[j];}
  }
  for(int j=0;j<28;j++)if(cap[j]<need[j])return;
  count[2]++;
  M t=take;
  for(int j=27;j>=0;j--)if(t>>j&1)t^=B[j];
  if(t)return;
  count[3]++;
  cout<<bad<<' '<<sw<<' '<<vars<<'\n';
 };
 go(0,28-m,0);
 cerr<<"size "<<m<<" subsets "<<count[0]<<" degrees "<<count[1]
     <<" capacity "<<count[2]<<" parity "<<count[3]<<'\n';
}
