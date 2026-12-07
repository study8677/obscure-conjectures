#include <bits/stdc++.h>
using namespace std;
using U=uint32_t;
constexpr U F=(1u<<28)-1;
U M[70][4][128],A[28];
uint8_t seen[1u<<25];
bool get(U x){return (seen[x>>3]>>(x&7))&1;}
void mark(U x){seen[x>>3]|=1u<<(x&7);}
bool take(U x){uint8_t &s=seen[x>>3];unsigned b=1u<<(x&7);bool res=s&b;s^=res?b:0;return res;}
int main(int argc,char**argv){
 int k=atoi(argv[1]), N;cin>>N;
 for(auto &x:A)cin>>x;
 for(int i=0;i<N;i++){
  int p[28];for(auto &x:p)cin>>x;
  for(int seg=0;seg<4;seg++)for(int a=1;a<128;a++)
   M[i][seg][a]=M[i][seg][a&(a-1)]|(1u<<p[7*seg+__builtin_ctz(a)]);
 }
 auto viable=[&](U x,U &fl){
  U Y=F^x;fl=0;int par=-1;
  for(U z=Y;z;z&=z-1){
   int j=__builtin_ctz(z),d=__builtin_parity(A[j]&Y);
   if(k%2==0){if(par<0)par=d;else if(par!=d)return false;}
   else if(d)fl|=1u<<j;
  }
  if(k%2)for(U z=Y;z;z&=z-1){
   int j=__builtin_ctz(z);if(__builtin_popcount((A[j]^fl^((fl>>j&1)?Y:0))&Y&~(1u<<j))<6)return false;
  }
  return true;
 };
 vector<U> els;
 for(U x=(1u<<k)-1;x<=F;){U fl;if(viable(x,fl)){mark(x);els.push_back(x);}
  U a=x&-x,r=x+a;x=((r^x)>>2)/a|r;
 }
 cout<<k<<" "<<els.size()<<endl;
 vector<U> todo;size_t total=0;
 for(U x:els)if(take(x)){
  todo.clear();todo.push_back(x);
  for(size_t j=0;j<todo.size();j++){
   U a=todo[j];auto v0=a&127u,v1=(a>>7)&127u,v2=(a>>14)&127u,v3=a>>21;
   for(int i=0;i<N;i++){
    U b=M[i][0][v0]|M[i][1][v1]|M[i][2][v2]|M[i][3][v3];
    if(take(b))todo.push_back(b);
   }
  }
  // The smallest numerical mask is enough; it is the seed x.
  U fl;assert(viable(x,fl));
  cout<<x<<" "<<todo.size()<<" "<<(F^x)<<" "<<fl<<endl;total+=todo.size();
 }
 assert(total==els.size());
}
