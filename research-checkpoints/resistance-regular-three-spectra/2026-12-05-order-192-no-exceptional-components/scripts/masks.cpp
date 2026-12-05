#include <iostream>
#include <array>
#include <cstdint>
#include <cstdlib>
using U=uint32_t;
int main(){
 int id,k; while(std::cin>>id>>k){
  U adj[27]={};
  for(int i=0;i<k;i++)for(int j=0;j<k;j++){
    int x;std::cin>>x;
    if(id==2&&x==1)adj[i]|=U(1)<<j;
  }
  if(id!=2)continue;
  if(k!=27)std::abort();
  std::array<uint64_t,28> counts{};
  for(U s=(U(1)<<27)-1;s;s--){
    int m=__builtin_popcount(s);
    if(m<13)continue;
    bool ok=true;
    for(U t=s;t;t&=t-1){
      int i=__builtin_ctz(t),d=__builtin_popcount(s&adj[i]);
      if(d<12||(d&1)){ok=false;break;}
    }
    if(ok){++counts[m];std::cout<<s<<"\n";}
  }
 }
}
