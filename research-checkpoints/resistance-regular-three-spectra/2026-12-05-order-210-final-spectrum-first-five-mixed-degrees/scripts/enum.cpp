#include <bits/stdc++.h>
using namespace std;
using V=array<int,8>;
int dot(const V&a,const V&b){int x=0;for(int j=0;j<8;j++)x+=a[j]*b[j];return x;}
V W[28],Z,vec;
int order[28],base[29][29],coef[28],want, id;
long long count0;
void run(int i,int k,int score,uint64_t mask){
 if(i+k>28||score+base[i][k]<want)return;
 if(!k){
  if(score!=want||vec!=Z)return;
  count0++;
  cout<<id<<' '<<mask<<'\n';return;
 }
 int j=order[i];
 run(i+1,k,score,mask);
 for(int s:{1,-1}){
  for(int q=0;q<8;q++)vec[q]+=s*W[j][q];
  run(i+1,k-1,score+s*coef[j],mask|(uint64_t(s==1?1:2)<<(2*j)));
  for(int q=0;q<8;q++)vec[q]-=s*W[j][q];
 }
}
int main(int argc,char**argv){
 int m=atoi(argv[1]);
 for(auto&w:W)for(auto&x:w)cin>>x;
 int q;cin>>q;
 for(id=0;id<q;id++){
  for(auto&x:Z)cin>>x;
  want=dot(Z,Z);vec={};
  iota(order,order+28,0);
  for(int j=0;j<28;j++)coef[j]=dot(Z,W[j]);
  sort(order,order+28,[](int a,int b){return abs(coef[a])>abs(coef[b]);});
  for(int i=27;i>=0;i--)for(int k=1;k<=m&&i+k<=28;k++)base[i][k]=abs(coef[order[i]])+base[i+1][k-1];
  count0=0;run(0,m,0,0);cerr<<id<<' '<<count0<<'\n';
 }
}
