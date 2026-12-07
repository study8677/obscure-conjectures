#include <algorithm>
#include <iostream>
#include <vector>
#include <array>
#include <map>
#include <string>
#include <sstream>
using namespace std;
const int INF=1000000000;
struct Item{int r,m,p,c;};
int dp[114][8][241];
int main(int argc,char** argv){
 if(argc!=4)return 1;
 int H=stoi(argv[1]), R=stoi(argv[2]), P=stoi(argv[3]);
 int a,b,r,m,p,c; string ty;
 map<array<int,3>,int> dict;
 while(cin>>ty&&ty!="END"&&cin>>a>>b>>r>>m>>p>>c){
   array<int,3> k={r,m,p};
   if(dict.count(k))dict[k]=min(dict[k],c);else dict[k]=c;
 }
 vector<Item> opts;
 for(auto [k,c]:dict){
  bool dom=false;
  for(auto [j,d]:dict)if(j[0]<=k[0]&&j[1]>=k[1]&&j[2]<=k[2]&&d<=c&&j!=k){dom=true;break;}
  if(!dom)opts.push_back(Item{k[0],k[1],k[2],c});
 }
 for(auto& row:dp)for(auto& j:row){j[0]=0;fill(j+1,j+241,INF);}
 for(int r=1;r<=R;++r)for(int p=0;p<=P;++p){
  for(int n=1;n<=H;++n)dp[r][p][n]=dp[r-1][p][n];
  for(auto i:opts)if(i.r<=r&&i.p<=p){
   auto& d=dp[r-i.r][p-i.p];
   for(int n=1;n<=H;++n)dp[r][p][n]=min(dp[r][p][n],i.c+d[max(0,n-i.m)]);
  }
 }
 string l;
 int q=0,w=0,mincost=INF;
 getline(cin,l);
 while(getline(cin,l)){
  istringstream ss(l);
  int r,p,m,c,s,p0,n;
  if(!(ss>>r>>p>>m>>c))continue;
  ++q;
  mincost=min(mincost,dp[r][p][m]);
  if(dp[r][p][m]<=c){
   ++w;
   if(ss>>s>>p0>>n)cout<<s<<' '<<p0<<' '<<n<<' '<<dp[r][p][m]<<' '<<c<<'\n';
  }
 }
 cerr<<q<<" profiles "<<w<<" retained, min cost "<<mincost<<'\n';
}
