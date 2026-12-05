#include <bits/stdc++.h>
using namespace std;using U=unsigned;
struct Slice{int n;U adj[32],bad[32];
 uint64_t cnt=0,good=0;
 void step(U can,U used,int need,int e){
  if(need==0){
   if(e!=71)return;
   ++cnt;
   for(U s=used;s;s&=s-1)if(__builtin_popcount(adj[__builtin_ctz(s)]&used)>10)return;
   for(U s=used;s;s&=s-1)for(U t=s&(s-1);t;t&=t-1){
    int i=__builtin_ctz(s),j=__builtin_ctz(t);bool a=(adj[i]>>j)&1;
    // Add the marked common neighbor outside the 15-set.
    if(__builtin_popcount(adj[i]&adj[j]&used)+1>(a?10:9))return;
   }
   ++good;return;
  }
  if(__builtin_popcount(can)<need||e>71||e+need*10<71)return;
  int i=__builtin_ctz(can);U bit=1u<<i;U tail=can^bit;
  int k=__builtin_popcount(used&adj[i]);
  if(k<=10)step(tail&~bad[i],used|bit,need-1,e+k);
  step(tail,used,need,e);
 }
};
int main(){int q;cin>>q;while(q--){string t,m;int orb;Slice d{};cin>>t>>m>>orb>>d.n;for(int i=0;i<d.n;i++)cin>>d.adj[i];for(int i=0;i<d.n;i++)cin>>d.bad[i];d.step((1u<<d.n)-1,0,15,0);cout<<t<<' '<<m<<' '<<orb<<' '<<d.n<<' '<<d.cnt<<' '<<d.good<<endl;}}
