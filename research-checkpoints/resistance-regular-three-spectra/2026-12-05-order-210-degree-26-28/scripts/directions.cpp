#include <bits/stdc++.h>
using namespace std;
int r,sc,n,H[8][8],V[240][8],k[8];
uint64_t total=0, kept=0;
void rec(int i,int val){
 if(i==r){
  if(val%sc || val/sc<924 || (val/sc)%2)return;
  ++total;int cnt[31]{};
  for(int j=0;j<n;j++){
   int w=0;for(int u=0;u<r;u++)w+=k[u]*V[j][u];
   if(28<=w&&w<=30)cnt[w]++;
  }
  int norm=val/sc;
  if(28*cnt[28]+29*cnt[29]+30*cnt[30]<norm)return;
  vector<array<int,3>> opts;
  for(int a=0;a<=cnt[28]&&28*a<=norm;a++)for(int b=0;b<=cnt[29]&&28*a+29*b<=norm;b++){
   int s=norm-28*a-29*b;
   if(s%30)continue;
   int c=s/30;
   if(c<=cnt[30]&&a+b+c>=33&&a+b+c<=87)opts.push_back({a,b,c});
  }
  if(opts.empty())return;
  kept++;
  cout<<norm<<' '<<cnt[28]<<' '<<cnt[29]<<' '<<cnt[30];
  for(int j:k)cout<<' '<<j;
  cout<<' '<<opts.size();
  for(auto [a,b,c]:opts)cout<<' '<<a<<' '<<b<<' '<<c;
  cout<<endl;
  return;
 }
 int basis=0;for(int j=0;j<i;j++)basis+=H[i][j]*k[j];
 for(int y=0;;y++){
  int delta=y*(2*basis+y*H[i][i]);
  if(val+delta>2610*sc)break;
  k[i]=y;rec(i+1,val+delta);
 }
}
int main(){
 while(cin>>r>>sc>>n){
  for(int i=0;i<r;i++)for(int j=0;j<r;j++)cin>>H[i][j];
  for(int i=0;i<n;i++)for(int j=0;j<r;j++)cin>>V[i][j];
  if(r==8){rec(0,0);cerr<<total<<' '<<kept<<endl;}
 }
}
