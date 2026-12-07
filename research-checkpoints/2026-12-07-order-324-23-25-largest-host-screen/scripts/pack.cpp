#include <iostream>
#include <map>
#include <array>
#include <vector>
#include <algorithm>
using namespace std;
const int INF=1000000000;
int dp[83][9][222];
int main(){
 map<array<int,3>,int> best;
 int r,p,m,c;
 while(cin>>r>>p>>m>>c){
  array<int,3>K={r,p,m};
  if(!best.count(K)||c<best[K])best[K]=c;
 }
 vector<array<int,4>> use;
 for(auto [a,c]:best){
   bool dom=false;for(auto [b,z]:best)if(a!=b&&b[0]<=a[0]&&b[1]<=a[1]&&b[2]>=a[2]&&z<=c){dom=true;break;}
   if(!dom)use.push_back({a[0],a[1],a[2],c});
 }
 for(auto &a:dp)for(auto &b:a)fill(b+1,b+222,INF);
 for(r=1;r<=82;r++)for(p=0;p<=8;p++){
  for(m=1;m<=221;m++)dp[r][p][m]=dp[r-1][p][m];
  for(auto t:use)if(t[0]<=r&&t[1]<=p)
   for(m=1;m<=221;m++)dp[r][p][m]=min(dp[r][p][m],t[3]+dp[r-t[0]][p-t[1]][max(0,m-t[2])]);
 }
 for(r=0;r<=82;r++)for(p=0;p<=8;p++)for(m=0;m<=221;m++)cout<<dp[r][p][m]<<"\n";
}
