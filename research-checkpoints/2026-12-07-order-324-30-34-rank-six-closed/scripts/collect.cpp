#include <algorithm>
#include <iostream>
#include <vector>
#include <array>
#include <map>
using namespace std;
using I=long long;
const int DEN=1000000, INF=1000000000;
struct Item{char ty;int a,b,r,m,p,c;};
int dp[76][8][274];
int main(int argc,char** argv){
 if(argc!=2)return 1; int t=stoi(argv[1]);
 Item z;
 vector<Item> big;
 map<array<int,3>,int> dict;
 string ty;while(cin>>ty&&ty!="END"&&cin>>z.a>>z.b>>z.r>>z.m>>z.p>>z.c){
   z.ty=ty[0];
   array<int,3> k={z.r,z.m,z.p};
   if(dict.count(k))dict[k]=min(dict[k],z.c);else dict[k]=z.c;
 }
 vector<Item> opts;
 for(auto [k,c]:dict){
  bool dom=false;
  for(auto [j,d]:dict)if(j[0]<=k[0]&&j[1]>=k[1]&&j[2]<=k[2]&&d<=c&&j!=k){dom=true;break;}
  if(!dom)opts.push_back(Item{'X',0,0,k[0],k[1],k[2],c});
 }
 for(auto& row:dp)for(auto& j:row){j[0]=0;fill(j+1,j+274,INF);}
 for(int r=1;r<=75;++r)for(int p=0;p<=7;++p){
  for(int n=1;n<=273;++n)dp[r][p][n]=dp[r-1][p][n];
  for(auto i:opts)if(i.r<=r&&i.p<=p){
   auto& d=dp[r-i.r][p-i.p];
   for(int n=1;n<=273;++n)dp[r][p][n]=min(dp[r][p][n],i.c+d[max(0,n-i.m)]);
  }
 }

 int s,p,N,D,q=0,w=0;
 while(cin>>s>>p>>N>>D){
   ++q;
   if(dp[76-s-t][7-p][273-N]<=D){++w;cout<<s<<' '<<p<<' '<<N<<' '<<D<<'\n';}
 }
 cout<<t<<" : "<<q<<" profiles, "<<w<<" retained."<<'\n';
}
