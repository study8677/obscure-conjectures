#include <cassert>
#include <cstdint>
#include <iostream>
using U=std::uint32_t;
int main(){
 U A[27];for(auto &x:A){std::cin>>x;assert(std::cin);}
 unsigned degree=0,triangle=0;
 // Exactly the 27 choose 20 masks, in ascending order (Gosper's identity).
 for(U S=(1u<<20)-1;S<(1u<<27);){
  bool ok=true;
  for(U u=S;u;u&=u-1){
   int k=16-__builtin_popcount(A[__builtin_ctz(u)]&S);
   if(k<0||k>6||k%2){ok=false;break;}
  }
  if(ok){
   ++degree;
   for(U u=S;u;u&=u-1){
    U H=A[__builtin_ctz(u)]&S;
    int k=16-__builtin_popcount(H),e=0;
    for(U v=H;v;v&=v-1)e+=__builtin_popcount(A[__builtin_ctz(v)]&v&(v-1));
    int m=73-k/2-e;
    if(m<0||m>7*k){ok=false;break;}
   }
   if(ok){++triangle;std::cout<<S<<'\n';}
  }
  U low=S&(-S),bump=S+low;
  S=bump|(((bump^S)>>2)/low);
 }
 std::cerr<<degree<<" "<<triangle<<"\n";
}
