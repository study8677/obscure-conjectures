// Independent m=24 orientation census using the omitted cycle/matching reduction.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;using M=uint32_t;
int main(){
 vector<pair<int,int>> E;
 int ids[8][8]{};
 for(int i=0;i<8;i++)for(int j=i+1;j<8;j++){ids[i][j]=ids[j][i]=E.size();E.emplace_back(i,j);}
 for(auto omit:array<array<pair<int,int>,4>,2>{{
  {{{0,1},{1,2},{2,3},{0,3}}},{{{0,1},{2,3},{4,5},{6,7}}}
 }}){
  M cut=0; array<int,8> tot{};
  for(auto[u,v]:omit)cut|=1u<<ids[u][v];
  M P=((1u<<28)-1)^cut, Q=P&(P-1);
  for(int i=0;i<28;i++)if(P>>i&1){auto[u,v]=E[i];++tot[u];++tot[v];}
  for(M s=Q;;s=(s-1)&Q){
   int k=popcount(s);
   if(k%2==0){
    array<int,8> d{};
    for(M b=s;b;b&=b-1){auto[u,v]=E[countr_zero(b)];++d[u];++d[v];}
    bool ok=true;
    for(M b=P;b;b&=b-1){
     int i=countr_zero(b);auto[u,v]=E[i];int degree=tot[u]+tot[v]-2;
     degree+= (s>>i&1)?24-k-2*(tot[u]+tot[v]-d[u]-d[v]):k-2*(d[u]+d[v]);
     if(degree!=10&&degree!=12&&degree!=14){ok=false;break;}
    }
    if(ok)cout<<cut<<' '<<s<<'\n';
   }
   if(!s)break;
  }
 }
}
