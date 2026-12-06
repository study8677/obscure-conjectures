#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
int n, chosen[16]; vector<int> root;
map<int,int64_t> hist; map<pair<int,int>,int64_t> rigid;
int rank_mod3(){
 int A[16][6];
 for(int i=0;i<n;i++)for(int j=0;j<6;j++)A[i][j]=1+((chosen[i]>>j)&1);
 int r=0;
 for(int j=0;j<6;j++){
  int p=r;while(p<n&&!A[p][j])++p;
  if(p==n)continue;
  for(int k=0;k<6;k++)swap(A[p][k],A[r][k]);
  for(int i=r+1;i<n;i++){
   int z=A[i][j],y=A[r][j];
   for(int k=j;k<6;k++)A[i][k]=(y*A[i][k]+6-z*A[r][k])%3;
  }
  ++r;
 }
 return r;
}
void visit(int i,int k,int e){
 if(k==n){
  ++hist[e];
  if(n==14&&e>=60){
   int u=0,v=63;
   for(int j=0;j<k;j++)u|=chosen[j],v&=chosen[j];
   int same=__builtin_popcount((63^u)|v),r=rank_mod3();
   assert(same==1&&r==6);
   ++rigid[{e,same}];
  }
  return;
 }
 if(16-i<n-k)return;
 visit(i+1,k,e);
 for(int v:{root[i],63^root[i]}){
  int t=e;for(int j=0;j<k;j++)t+=__builtin_popcount(v^chosen[j])==2;
  chosen[k]=v;visit(i+1,k+1,t);
 }
}
int main(){
 for(int b=0;b<32;b++)if(__builtin_popcount(b)%2)root.push_back(b);
 assert(root.size()==16);
 for(int k:{14,16}){
  n=k;hist.clear();
  visit(0,0,0);int64_t total=0;
  for(auto [e,c]:hist){total+=c;cout<<n<<" "<<e<<" "<<c<<"\n";}
  assert(hist.rbegin()->first==(n==14?61:80));
  assert(total==(n==14?1966080:65536));
 }
 for(auto [p,c]:rigid)cout<<"rigid "<<p.first<<" "<<p.second<<" 6 "<<c<<"\n";
}
