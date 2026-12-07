#include <iostream>
#include <map>
#include <array>
#include <vector>
#include <algorithm>
using namespace std;
const int INF=1000000000;
int dp[83][9][222][2];
int main(){
 map<array<int,4>,int> best;
 int r,p,m,c,q;
 while(cin>>r>>p>>m>>c>>q){
  array<int,4>K={r,p,m,q};if(!best.count(K)||c<best[K])best[K]=c;
 }
 vector<array<int,5>> use;
 for(auto [a,c]:best){
   bool dom=false;for(auto [b,z]:best)if(a!=b&&b[0]<=a[0]&&b[1]<=a[1]&&b[2]>=a[2]&&b[3]>=a[3]&&z<=c){dom=true;break;}
   if(!dom)use.push_back({a[0],a[1],a[2],c,a[3]});
 }
 for(auto &a:dp)for(auto &b:a)for(int m=0;m<=221;m++){b[m][0]=m?INF:0;b[m][1]=INF;}
 for(r=1;r<=82;r++)for(p=0;p<=8;p++){
  for(m=0;m<=221;m++)for(q=0;q<2;q++)dp[r][p][m][q]=dp[r-1][p][m][q];
  for(auto t:use)if(t[0]<=r&&t[1]<=p)
   for(m=0;m<=221;m++)for(q=0;q<2;q++)
    dp[r][p][m][q]=min(dp[r][p][m][q],t[3]+dp[r-t[0]][p-t[1]][max(0,m-t[2])][max(0,q-t[4])]);
 }
 for(r=0;r<=82;r++)for(p=0;p<=8;p++)for(m=0;m<=221;m++)cout<<dp[r][p][m][0]<<" "<<dp[r][p][m][1]<<"\n";
}
