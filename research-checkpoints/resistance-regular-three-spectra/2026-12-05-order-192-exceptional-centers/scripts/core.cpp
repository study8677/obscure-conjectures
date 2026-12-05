#include <cstdint>
#include <iostream>
#include <algorithm>
using U=uint64_t;
static U good[64],adj[64];
static int peak=0; static uint64_t ncl=0, good12=0;
int pop(U x){return __builtin_popcountll(x);}
int id(U x){return __builtin_ctzll(x);}
void leaf(U R){
 ++ncl;
 peak=std::max(peak,pop(R));
 U live=R;
 for(;;){
  U drop=0;
  for(U S=live;S;S&=S-1) { int i=id(S); if(pop(adj[i]&live)<12)drop|=U(1)<<i; }
  if(!drop)break;
  live&=~drop;
 }
 if(live){
   ++good12;
   if(good12<5)std::cout<<"12-core "<<std::hex<<live<<std::dec<<" size "<<pop(live)<<"\n";
 }
}
void run(U R,U P,U X){
 if(!P&&!X){ leaf(R);return; }
 int pivot=-1,m=-1;
 for(U S=P|X;S;S&=S-1){int j=id(S), x=pop(good[j]&P);if(x>m){pivot=j;m=x;}}
 for(U S=P&~good[pivot];S;S&=S-1){
  int j=id(S); U b=U(1)<<j;
  run(R|b,P&good[j],X&good[j]); P^=b; X|=b;
 }
}
int main(){
 int norm,k;
 while(std::cin>>norm>>k){
  if(k<1||k>64)return 1;
  peak=0;ncl=good12=0;
  for(int i=0;i<k;i++){
   good[i]=adj[i]=0;
   for(int j=0;j<k;j++){int d;std::cin>>d;
      if(d==1)adj[i]|=U(1)<<j;
      if(i!=j&&(d==1||d==0))good[i]|=U(1)<<j;
   }
  }
  run(0,k==64?~U(0):(U(1)<<k)-1,0);
  std::cout<<norm<<" maximals "<<ncl<<"; max size "<<peak<<"; nonempty 12-core "<<good12<<"\n";
 }
}
