#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <set>
using namespace std;
using S=long long;
int pc(int a){return __builtin_popcount((unsigned)a);}
int f,m,am,af,maskM;vector<pair<int,int>> edges;vector<int> D,B,R,Fg,cap;
vector<int> N;vector<int> Midx,Mcur;
S graphs,cross,solutions;
struct Opt {int n,miss;S covered,missp;};
vector<Opt> O;
vector<int> u,mv;
vector<S> prefix;
int Ii[12][12];
bool earlyPSD(){
 int n=0,s=0;
 for(int x:D)if(x){n++;s+=x;}
 if(s*20>n*(40+n))return false;
 return true;
}
void emit(){
 graphs++;
 int nn=N.size();vector<int> fm(f);vector<vector<int>> A(m);
 for(int i=0;i<m;i++)for(int j=0;j<f;j++)if(N[i]>>j&1)fm[j]|=1<<i;
 for(int i=0;i<m;i++){
  int T=N[i];
  for(int k=0;k<=maskM;k++)if(!(k>>i&1)&&pc(k)>=m-4){
   bool ok=true;
   for(int j=0;j<f;j++)if(pc(T&Fg[j])+pc(fm[j]&k)+am>(T>>j&1?9:6)){ok=false;break;}
   if(ok)A[i].push_back(k);
  }
  if(A[i].empty())return;
 }
 vector<int> B0(m,-1),ix(m);
 for(int j=0;j<m;j++)ix[j]=j;
 sort(ix.begin(),ix.end(),[&](int x,int y){return A[x].size()<A[y].size();});
 auto rec=[&](auto&& rec,int k)->void{
  if(k==m){
   solutions++;cout<<"GRAPH "<<am<<" "<<f<<" "<<m<<" ";
   for(int x:Fg)cout<<x<<" ";for(int x:N)cout<<x<<" ";for(int x:B0)cout<<x<<" ";cout<<"\n";
   return;
  }
  int i=ix[k];
  for(int v:A[i]){
   bool ok=true;
   for(int j=0;j<m;j++)if(B0[j]>=0){
    if((B0[j]>>i&1)!=(v>>j&1)||pc(B0[j]&v)+pc(N[i]&N[j])+am>(v>>j&1?10:7)){ok=false;break;}
   }
   if(ok){B0[i]=v;rec(rec,k+1);B0[i]=-1;}
  }
 };
 rec(rec,0);
}
void crossrec(int start,int capsum,S missp){
 int lev=N.size();
 if(lev==m){cross++;emit();return;}
 int mincost=(f-3)*(f-4)/2;
 if(capsum<(m-lev)*mincost)return;
 S forcap=0;int form=0;
 for(int j=0;j<(int)cap.size();j++)if(u[j]>=cap[j])forcap|=1ll<<j;
 for(int j=0;j<f;j++)if(mv[j]>=5)form|=1<<j;
 for(int i=start;i<(int)O.size();i++){
  auto a=O[i];
  if(a.missp&missp||a.miss&form||a.covered&forcap)continue;
  S q=a.covered;
  int sz=__builtin_popcountll(q);
  if(capsum-sz<(m-lev-1)*mincost)continue;
  for(S z=q;z;z&=z-1)u[__builtin_ctzll(z)]++;
  for(int z=a.miss;z;z&=z-1)mv[__builtin_ctz(z)]++;
  N.push_back(a.n);crossrec(i+(pc(a.miss)>=2),capsum-sz,missp|a.missp);N.pop_back();
  for(S z=q;z;z&=z-1)u[__builtin_ctzll(z)]--;
  for(int z=a.miss;z;z&=z-1)mv[__builtin_ctz(z)]--;
 }
}
void full(){
 Fg.resize(f);for(int i=0;i<f;i++)Fg[i]=af^B[i]^(1<<i);
 cap.clear();int C=0;
 for(auto [i,j]:edges){
  int q=(Fg[i]>>j&1?8:5)-pc(Fg[i]&Fg[j])-am;
  if(q<0)return;
  C+=q;cap.push_back(q);
 }
 if(C<m*((f-3)*(f-4)/2))return;
 // Principal indicator test on the full residual Gram.
 for(int b=1;b<=af;b++){
  int r=pc(b);int e=0;
  for(int p=b;p;p&=p-1)e+=pc(B[__builtin_ctz(p)]&b);
  if(20*e>r*(40+r))return;
 }
 // Four/five-leaf star projections of the full residual Gram.
 for(int i=0;i<f;i++)if(D[i]>=4){
  int extra=0;
  for(int j=0;j<f;j++)if(i!=j){
   int c=pc(B[i]&B[j]);
   if((B[i]>>j&1)?c>0:c>1)return;
   if(!(B[i]>>j&1))extra+=c;
  }
  if(D[i]==5&&extra>1)return;
 }
 S fullcap=0;
 for(int j=0;j<(int)cap.size();j++)if(!cap[j])fullcap|=1ll<<j;
 O.clear();
 for(int miss=0;miss<=af;miss++)if(pc(miss)<=3){
  int N=af^miss;S c=0,p=0;bool ok=true;
  for(int k=0;k<(int)edges.size();k++){
   auto [i,j]=edges[k];
   if((miss>>i&1)&&(miss>>j&1)){
    if(!(Fg[i]>>j&1)){ok=false;break;}
    p|=1ll<<k;
   }
   if((N>>i&1)&&(N>>j&1))c|=1ll<<k;
  }
  if(ok&&!(c&fullcap))O.push_back({N,miss,c,p});
 }
 if(O.empty())return;
 // All possible M cross rows use the masks above; subset pair-capacity cuts.
 for(int s=1;s<=af;s++){
  int budget=0;S ep=0;
  for(int k=0;k<(int)edges.size();k++){
   auto[i,j]=edges[k];if((s>>i&1)&&(s>>j&1)){budget+=cap[k];ep|=1ll<<k;}
  }
  int needs=100;
  for(auto&o:O)needs=min(needs,__builtin_popcountll(ep&o.covered));
  if(needs*m>budget)return;
 }
 u.assign(edges.size(),0);mv.assign(f,0);crossrec(0,C,0);
}
void build(int i){
 if(i==f){full();return;}
 int avail=0;
 for(int j=i+1;j<f;j++)if(R[j]>0&&D[i]+D[j]>=f-5+am)avail|=1<<j;
 int d=R[i];if(pc(avail)<d)return;
 for(int s=avail;;s=(s-1)&avail){
  if(pc(s)==d){
   B[i]|=s;
   for(int x=s;x;x&=x-1){int j=__builtin_ctz(x);B[j]|=1<<i;--R[j];}
   bool ok=true;
   for(int x=s;x&&ok;x&=x-1){int j=__builtin_ctz(x);if((D[i]>=4||D[j]>=4)&&(B[i]&B[j]))ok=false;}
   if(ok)build(i+1);
   for(int x=s;x;x&=x-1){int j=__builtin_ctz(x);B[j]^=1<<i;++R[j];}
   B[i]^=s;
  }
  if(!s)break;
 }
}
void degrees(int i,int lower){
 if(i==f){if(!earlyPSD())return;int s=0;for(int a:D)s+=a;if(s&1)return;
  R=D;B.assign(f,0);build(0);return;}
 for(int d=lower;d<=5;d++){D[i]=d;degrees(i+1,d);}
}
int main(){
 for(am=0;am<=1;am++)for(f=8;f<=10;f++){
  m=14-am-f;maskM=(1<<m)-1;af=(1<<f)-1;edges.clear();
  for(int i=0;i<f;i++)for(int j=i+1;j<f;j++)edges.push_back({i,j});
  D.resize(f);graphs=cross=solutions=0;degrees(0,0);
  cout<<"SUMMARY "<<am<<" "<<f<<" "<<m<<" "<<cross<<" "<<graphs<<" "<<solutions<<"\n"<<flush;
 }
}
