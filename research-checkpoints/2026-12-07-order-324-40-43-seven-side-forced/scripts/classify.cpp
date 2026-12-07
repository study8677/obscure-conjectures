#include <algorithm>
#include <iostream>
#include <vector>
#include <array>
#include <map>
using namespace std;
using I=long long;
const int DEN=1000000, INF=1000000000;
struct Item{char ty;int a,b,r,m,p,c;};
int dp[82][7][231];
int main(){
 Item z;
 vector<Item> big;
 map<array<int,3>,int> dict;
 while(cin>>z.ty>>z.a>>z.b>>z.r>>z.m>>z.p>>z.c){
   if(z.ty=='S'||z.ty=='D'||z.ty=='G'||z.ty=='F'||z.ty=='V'||z.ty=='Y'){big.push_back(z);continue;}
   array<int,3> k={z.r,z.m,z.p};
   if(dict.count(k))dict[k]=min(dict[k],z.c);else dict[k]=z.c;
 }
 vector<Item> opts;
 for(auto [k,c]:dict){
  bool dom=false;
  for(auto [j,d]:dict)if(j[0]<=k[0]&&j[1]>=k[1]&&j[2]<=k[2]&&d<=c&&j!=k){dom=true;break;}
  if(!dom)opts.push_back(Item{'X',0,0,k[0],k[1],k[2],c});
 }
 for(auto& row:dp)for(auto& j:row){j[0]=0;fill(j+1,j+231,INF);}
 for(int r=1;r<=81;++r)for(int p=0;p<=6;++p){
  for(int n=1;n<=230;++n)dp[r][p][n]=dp[r-1][p][n];
  for(auto i:opts)if(i.r<=r&&i.p<=p){
   auto& d=dp[r-i.r][p-i.p];
   for(int n=1;n<=230;++n)dp[r][p][n]=min(dp[r][p][n],i.c+d[max(0,n-i.m)]);
  }
 }
 int nn=0,check=0;
 auto can=[&](Item a,Item b){
   int R=81-a.r-b.r,P=6-a.p-b.p,C=36*DEN/5-a.c-b.c,M=230-a.m-b.m;
   if(R<0||P<0||C<0)return;
   ++check;
   if(dp[R][P][M]<=C){++nn;cout<<a.ty<<' '<<a.b<<' '<<a.p<<" ; "<<b.ty<<' '<<b.b<<' '<<b.p<<" ; "<<M<<' '<<dp[R][P][M]<<' '<<C<<'\n';}
 };
 for(size_t j=0;j<big.size();j++){
  auto a=big[j];
  if(a.ty=='Y')can(a,Item{'-',0,0,0,0,0,0});
  for(size_t k=j;k<big.size();k++){
    auto b=big[k];
    if(a.ty=='Y'||b.ty=='Y')can(a,b);
  }
 }
 cout<<"Tested "<<check<<" large profiles; retained "<<nn<<" with at least one large size-six smaller side and none larger.\n";
}
