#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;using M=uint32_t;
int main(){
 M adj[27]{};int gen[6][27]{};
 for(auto &a:adj)if(!(cin>>a))return 1;
 for(auto &p:gen)for(auto &v:p)if(!(cin>>v))return 1;
 constexpr M N=1u<<27;
 vector<bool> seen(N); vector<M> bfs; long long good[28]{}, weighted[28]{};
 for(M a=1;a<N;a++){
  if(seen[a])continue;
  int k=popcount(a);if(k<20||k>26||k%2==1)continue;
  bool ok=true;
  for(M t=a;t;t&=t-1){
   int i=countr_zero(t);int d=popcount(adj[i]&a);
   if(d!=13&&d!=15){ok=false;break;}
  }
  if(!ok)continue;
  ++good[k];
  bfs.clear();bfs.push_back(a);seen[a]=true;
  for(size_t i=0;i<bfs.size();i++)for(auto& p:gen){
   M t=0;for(M v=bfs[i];v;v&=v-1)t|=1u<<p[countr_zero(v)];
   if(!seen[t]){seen[t]=true;bfs.push_back(t);}
  }
  weighted[k]+=bfs.size();
  cout<<k<<' '<<a<<' '<<bfs.size()<<'\n';
 }
 for(int k=20;k<=26;k++)cerr<<k<<' '<<good[k]<<' '<<weighted[k]<<'\n';
}
