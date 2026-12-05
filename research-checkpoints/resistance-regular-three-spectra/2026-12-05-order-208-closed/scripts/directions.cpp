#include <bits/stdc++.h>
using namespace std;
int r,sc,n,H[8][8],V[240][8],k[8],N;
int total, maybe;
void rec(int i,int val){
 if(i==r){
  if(val%sc || val/sc<156 || (val/sc)%2)return;
  ++total;int p=0,q=0;
  for(int j=0;j<n;j++){
   int w=0;for(int u=0;u<r;u++)w+=k[u]*V[j][u];
   p+=w==13;q+=w==15;
  }
  int norm=val/sc;
  if(13*p+15*q<norm)return;
  vector<pair<int,int>> opt;
  for(int x=0;x<=p&&13*x<=norm;x++){
   int b=norm-13*x;if(b%15)continue;
   int y=b/15;if(y>q||x+y<12||x+y>100)continue;
   opt.push_back({x,y});
  }
  if(opt.empty())return;
  maybe++;
  cout<<r<<' '<<norm<<' '<<p<<' '<<q;
  for(int a=0;a<r;a++)cout<<' '<<k[a];
  cout<<' '<<opt.size();for(auto [x,y]:opt)cout<<' '<<x<<' '<<y;
  cout<<'\n';
  return;
 }
 int basis=0;for(int j=0;j<i;j++)basis+=H[i][j]*k[j];
 for(int y=0;;y++){
  int cost=y*(2*basis+y*H[i][i]);if(val+cost>1500*sc)break;
  k[i]=y;rec(i+1,val+cost);
 }
}
int main(){
 while(cin>>r>>sc>>n){
  for(int i=0;i<r;i++)for(int j=0;j<r;j++)cin>>H[i][j];
  for(int i=0;i<n;i++)for(int j=0;j<r;j++)cin>>V[i][j];
  total=maybe=0;rec(0,0);cerr<<r<<" total "<<total<<" possible "<<maybe<<"\n";
 }
}
