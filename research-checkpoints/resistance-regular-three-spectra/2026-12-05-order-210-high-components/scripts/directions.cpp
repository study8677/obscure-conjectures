#include <bits/stdc++.h>
using namespace std;
int r,sc,n,H[8][8],V[240][8],k[8];
uint64_t total=0, kept=0;
void rec(int i,int val){
 if(i==r){
  if(val%sc || val/sc<156 || (val/sc)%2)return;
  ++total;int cnt[18]{};
  for(int j=0;j<n;j++){
   int w=0;for(int u=0;u<r;u++)w+=k[u]*V[j][u];
   if(13<=w&&w<=17&&(w%2))cnt[w]++;
  }
  int norm=val/sc;
  if(13*cnt[13]+15*cnt[15]+17*cnt[17]<norm)return;
  vector<array<int,3>> opts;
  for(int a=0;a<=cnt[13]&&13*a<=norm;a++)for(int b=0;b<=cnt[15]&&13*a+15*b<=norm;b++){
   int s=norm-13*a-15*b;
   if(s%17)continue;
   int c=s/17;
   if(c<=cnt[17]&&a+b+c>=12&&a+b+c<=68)opts.push_back({a,b,c});
  }
  if(opts.empty())return;
  kept++;
  cout<<r<<' '<<norm<<' '<<cnt[13]<<' '<<cnt[15]<<' '<<cnt[17];
  for(int z=0;z<r;z++)cout<<' '<<k[z];
  cout<<' '<<opts.size();
  for(auto [a,b,c]:opts)cout<<' '<<a<<' '<<b<<' '<<c;
  cout<<endl;
  return;
 }
 int basis=0;for(int j=0;j<i;j++)basis+=H[i][j]*k[j];
 for(int y=0;;y++){
  int delta=y*(2*basis+y*H[i][i]);
  if(val+delta>1156*sc)break;
  k[i]=y;rec(i+1,val+delta);
 }
}
int main(){
 while(cin>>r>>sc>>n){
  for(int i=0;i<r;i++)for(int j=0;j<r;j++)cin>>H[i][j];
  for(int i=0;i<n;i++)for(int j=0;j<r;j++)cin>>V[i][j];
  if(r>=7){total=kept=0;rec(0,0);cerr<<r<<" "<<total<<' '<<kept<<endl;}
 }
}
