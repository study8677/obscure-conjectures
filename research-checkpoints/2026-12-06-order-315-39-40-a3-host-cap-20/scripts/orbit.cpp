#include <iostream>
#include <vector>
#include <utility>
#include <cstdint>
#include <bit>
int main(){for(int n=1;n<=7;++n){
 std::vector<std::pair<int,int>> e; int eid[7][7]={};
 for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)eid[i][j]=eid[j][i]=e.size(),e.push_back({i,j});
 uint32_t sw[6][21]{}; for(int s=0;s<n-1;++s)for(int j=0;j<(int)e.size();++j){
 auto [a,b]=e[j]; for(int* v:{&a,&b}) if(*v==s)*v=s+1;else if(*v==s+1)*v=s;sw[s][j]=uint32_t(1)<<eid[a][b];
 }
 const size_t total=1<<e.size();std::vector<uint8_t> used(total);std::vector<uint32_t> q;
 for(uint32_t x=0;x<total;++x) if(!used[x]){
  std::cout<<n<<" "<<x<<'\n';q.clear();q.push_back(x);used[x]=1;
  for(size_t h=0;h<q.size();++h)for(int s=0;s<n-1;++s){
   auto t=q[h];uint32_t y=0; while(t){y|=sw[s][std::countr_zero(t)];t&=t-1;}
   if(!used[y])used[y]=1,q.push_back(y);
  }
 }
}}
