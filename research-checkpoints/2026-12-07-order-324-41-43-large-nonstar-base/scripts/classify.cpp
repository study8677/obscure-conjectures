#include <algorithm>
#include <iostream>
#include <vector>
#include <array>
#include <map>
#include <numeric>
using namespace std;
using I=long long;
const I DEN=144403552893600LL, INF=1LL<<60;
struct Item{char type;int a,b,r,m,p;I c;};
I dp[85][7][173];vector<Item> opts;
int main(){
 Item z;
 while(cin>>z.type>>z.a>>z.b>>z.r>>z.m>>z.p>>z.c) opts.push_back(z);
 map<array<int,3>,I> dict;
 for(auto i:opts){
  array<int,3> k={i.r,i.m,i.p};
  if(dict.count(k))dict[k]=min(dict[k],i.c);else dict[k]=i.c;
 }
 vector<Item> inner;
 for(auto [k,c]:dict){
  bool dom=false;
  for(auto [j,d]:dict) if(j[0]<=k[0]&&j[1]>=k[1]&&j[2]<=k[2]&&d<=c&&j!=k){dom=true;break;}
  if(!dom)inner.push_back(Item{'X',0,0,k[0],k[1],k[2],c});
 }
 for(auto& row:dp)for(auto& j:row){j[0]=0;fill(j+1,j+173,INF);}
 for(int r=1;r<=84;++r)for(int p=0;p<=6;++p){
  for(int n=1;n<=172;++n) dp[r][p][n]=dp[r-1][p][n];
  for(auto i:inner)if(i.r<=r&&i.p<=p){
   auto& d=dp[r-i.r][p-i.p];
   for(int n=1;n<=172;++n)dp[r][p][n]=min(dp[r][p][n],i.c+d[max(0,n-i.m)]);
  }
 }
 vector<int> stars,active;
 int bS=0,num=0;
 auto classify=[&](auto&&self,int R,int P,int M,I C,size_t offset)->void{
  if(dp[R][P][M]>C)return;
  if(dp[R][0][M]<=C){
    ++num;
    for(int s:stars)cout<<s<<',';
    cout<<": ";
    for(int k:active){auto i=opts[k];cout<<i.type<<'('<<i.a<<','<<i.b<<','<<i.r<<','<<i.m<<','<<i.p<<"),";}
    cout<<" quiet-needed "<<M<<'\n';
  }
  if(M==0||P==0)return;
  for(size_t k=offset;k<opts.size();++k){
    auto i=opts[k];
    if(i.p>0&&i.p<=P&&i.r<=R&&i.c<=C&&dp[R-i.r][P-i.p][max(0,M-i.m)]<=C-i.c){
      active.push_back(k);
      self(self,R-i.r,P-i.p,max(0,M-i.m),C-i.c,k);
      active.pop_back();
    }
  }
 };
 auto star=[&](auto&&self,int smin,int R,int P,int M,I C)->void{
  if(!stars.empty()&&dp[R][P][M]<=C){
    ++bS;
    classify(classify,R,P,M,C,0);
  }
  for(int s=smin;s<=35&&s<=R&&P>0;++s){
   I c=(DEN/(s+1))*s;
   if(c>C||accumulate(stars.begin(),stars.end(),s)>76)continue;
   stars.push_back(s);
   self(self,s,R-s,P-1,M-s,C-c);
   stars.pop_back();
  }
 };
 star(star,25,84,6,172,36*DEN/5);
 cerr<<"viable stars "<<bS<<", packs "<<num<<", compact options "<<inner.size()<<", options "<<opts.size()<<'\n';
}
