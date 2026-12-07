#include <algorithm>
#include <iostream>
#include <vector>
#include <array>
#include <map>
using namespace std;
using I=long long;
const int DEN=1000000, INF=1000000000;
struct Item{char ty;int a,b,r,m,p,c;};
int dp[85][7][173];
int main(){
 Item z;
 vector<Item> big;
 map<array<int,3>,int> dict;
 while(cin>>z.ty>>z.a>>z.b>>z.r>>z.m>>z.p>>z.c){
   if(z.ty=='S'||z.ty=='D'){big.push_back(z);continue;}
   array<int,3> k={z.r,z.m,z.p};
   if(dict.count(k))dict[k]=min(dict[k],z.c);else dict[k]=z.c;
 }
 vector<Item> opts;
 for(auto [k,c]:dict){
  bool dom=false;
  for(auto [j,d]:dict)if(j[0]<=k[0]&&j[1]>=k[1]&&j[2]<=k[2]&&d<=c&&j!=k){dom=true;break;}
  if(!dom)opts.push_back(Item{'X',0,0,k[0],k[1],k[2],c});
 }
 for(auto& row:dp)for(auto& j:row){j[0]=0;fill(j+1,j+173,INF);}
 for(int r=1;r<=84;++r)for(int p=0;p<=6;++p){
  for(int n=1;n<=172;++n)dp[r][p][n]=dp[r-1][p][n];
  for(auto i:opts)if(i.r<=r&&i.p<=p){
   auto& d=dp[r-i.r][p-i.p];
   for(int n=1;n<=172;++n)dp[r][p][n]=min(dp[r][p][n],i.c+d[max(0,n-i.m)]);
  }
 }

 for(int s=20;s<=79;++s){
    int R=85-(s+6), C=36*DEN/5-(6*s*DEN)/(s+6);
    for(int p=0;p<=6;++p)for(int n=s+5;n<=min(s*6,172);++n){
       if(dp[R][6-p][172-n]<=C)cout<<s<<' '<<p<<' '<<n<<'\n';
    }
 }
}
