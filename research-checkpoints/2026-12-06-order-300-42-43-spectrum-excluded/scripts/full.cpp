#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <set>
using namespace std;
using S=unsigned __int128;
int ctz(S x){auto t=(unsigned long long)x;return t?__builtin_ctzll(t):64+__builtin_ctzll((unsigned long long)(x>>64));}
int pop(S x){return __builtin_popcountll((unsigned long long)x)+__builtin_popcountll((unsigned long long)(x>>64));}
using Z=__int128;
bool psd(const vector<vector<int>>&M){
 int n=M.size();vector<vector<Z>> a(n,vector<Z>(n));
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)a[i][j]=M[i][j];
 Z prev=1;
 for(int k=0;k<n;k++){
  Z d=a[k][k];if(d<0)return false;
  if(d==0){for(int i=k+1;i<n;i++)if(a[i][k]!=0)return false;continue;}
  for(int i=k+1;i<n;i++)for(int j=i;j<n;j++){
   Z q,r,s;if(__builtin_mul_overflow(a[i][j],d,&q)||__builtin_mul_overflow(a[i][k],a[j][k],&r)||__builtin_sub_overflow(q,r,&s))return true;if(s%prev)return true; a[i][j]=s/prev;a[j][i]=a[i][j];
  }
  prev=d;
 }
 return true;
}
int pc(int a){return __builtin_popcount((unsigned)a);}
int f,m,am,af,maskM;vector<pair<int,int>> edges;vector<int> D,B,R,Fg,cap;
vector<int> N;vector<int> Midx,Mcur;
long long graphs,cross,solutions;
struct Opt {int n,miss;S covered,missp;};
vector<Opt> O;
vector<int> u,mv;
vector<S> prefix;
int Ii[12][12];
bool earlyPSD(){
 int n=0,s=0;
 for(int x:D)if(x){n++;s+=x;}
 if(s*19>n*(38+n))return false;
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
   for(int j=0;j<f;j++)if(pc(T&Fg[j])+pc(fm[j]&k)+am>(T>>j&1?10:7)){ok=false;break;}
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
    if((B0[j]>>i&1)!=(v>>j&1)||pc(B0[j]&v)+pc(N[i]&N[j])+am>(v>>j&1?11:8)){ok=false;break;}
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
 for(int j=0;j<(int)cap.size();j++)if(u[j]>=cap[j])forcap|=S(1)<<j;
 for(int j=0;j<f;j++)if(mv[j]>=5)form|=1<<j;
 for(int i=start;i<(int)O.size();i++){
  auto a=O[i];
  if(a.missp&missp||a.miss&form||a.covered&forcap)continue;
  S q=a.covered;
  int sz=pop(q);
  if(capsum-sz<(m-lev-1)*mincost)continue;
  for(S z=q;z;z&=z-1)u[ctz(z)]++;
  for(int z=a.miss;z;z&=z-1)mv[__builtin_ctz(z)]++;
  N.push_back(a.n);crossrec(i+(pc(a.miss)>=2),capsum-sz,missp|a.missp);N.pop_back();
  for(S z=q;z;z&=z-1)u[ctz(z)]--;
  for(int z=a.miss;z;z&=z-1)mv[__builtin_ctz(z)]--;
 }
}
void full(){
 Fg.resize(f);for(int i=0;i<f;i++)Fg[i]=af^B[i]^(1<<i);
 cap.clear();int C=0;
 for(auto [i,j]:edges){
  int q=(Fg[i]>>j&1?9:6)-pc(Fg[i]&Fg[j])-am;
  if(q<0)return;
  C+=q;cap.push_back(q);
 }
 if(C<m*((f-3)*(f-4)/2))return;
 // Principal indicator test on the full residual Gram.
 for(int b=1;b<=af;b++){
  int r=pc(b);int e=0;
  for(int p=b;p;p&=p-1)e+=pc(B[__builtin_ctz(p)]&b);
  if(19*e>r*(38+r))return;
 }
 // Four/five-leaf star projections of the full residual Gram.
 for(int i=0;i<f;i++)if(D[i]>=4){
  int extra=0;
  for(int j=0;j<f;j++)if(i!=j){
   int c=pc(B[i]&B[j]);
   if((B[i]>>j&1)?c>0:c>(D[i]==5?1:2))return;
   if(!(B[i]>>j&1))extra+=c;
  }

 }
 vector<vector<int>> A(f,vector<int>(f));
 for(int i=0;i<f;i++)for(int j=0;j<f;j++)A[i][j]=i==j?39:Fg[i]>>j&1?1:-18;
 if(!psd(A))return;
 S fullcap=0;
 for(int j=0;j<(int)cap.size();j++)if(!cap[j])fullcap|=S(1)<<j;
 O.clear();
 for(int miss=0;miss<=af;miss++)if(pc(miss)<=3){
  int N=af^miss;S c=0,p=0;bool ok=true;
  for(int k=0;k<(int)edges.size();k++){
   auto [i,j]=edges[k];
   if((miss>>i&1)&&(miss>>j&1)){
    if(!(Fg[i]>>j&1)){ok=false;break;}
    p|=S(1)<<k;
   }
   if((N>>i&1)&&(N>>j&1))c|=S(1)<<k;
  }
  if(ok&&!(c&fullcap)){
     auto T=A; vector<int> w;
     for(int i=0;i<f;i++){int v=N>>i&1?2:-17;T[i].push_back(v);w.push_back(v);}
     w.push_back(23);T.push_back(w);
     if(psd(T))O.push_back({N,miss,c,p});
    }
 }
 if(O.empty())return;
 // All possible M cross rows use the masks above; subset pair-capacity cuts.
 for(int s=1;s<=af;s++){
  int budget=0;S ep=0;
  for(int k=0;k<(int)edges.size();k++){
   auto[i,j]=edges[k];if((s>>i&1)&&(s>>j&1)){budget+=cap[k];ep|=S(1)<<k;}
  }
  int needs=100;
  for(auto&o:O)needs=min(needs,pop(ep&o.covered));
  if(needs*m>budget)return;
 }
 u.assign(edges.size(),0);mv.assign(f,0);crossrec(0,C,0);
}
void build(int i){
 if(i==f){full();return;}
 int avail=0;
 for(int j=i+1;j<f;j++)if(R[j]>0&&D[i]+D[j]>=f-6+am)avail|=1<<j;
 int d=R[i];if(pc(avail)<d)return;
 for(int s=avail;;s=(s-1)&avail){
  if(pc(s)==d){
   bool canonical=true;
   for(int k=i+1;k<f&&canonical;k++)if(s>>k&1)
    for(int j=i+1;j<k;j++)if((avail>>j&1)&&!(s>>j&1)&&D[j]==D[k]&&B[j]==B[k]){canonical=false;break;}
   if(!canonical){if(!s)break;continue;}
   B[i]|=s;
   for(int x=s;x;x&=x-1){int j=__builtin_ctz(x);B[j]|=1<<i;--R[j];}
   bool ok=true;
   for(int x=s;x&&ok;x&=x-1){int j=__builtin_ctz(x);if((D[i]>=4||D[j]>=4)&&(B[i]&B[j]))ok=false;}
   if(ok){
      int fi=af^B[i]^(1<<i);
      for(int j=0;j<i;j++)if(pc(fi&(af^B[j]^(1<<j)))+am>(fi>>j&1?9:6))ok=false;
    }
    if(ok&&i>=4){
      vector<vector<int>> P(i+1,vector<int>(i+1));
      for(int u=0;u<=i;u++)for(int v=0;v<=i;v++)P[u][v]=u==v?39:B[u]>>v&1?-18:1;
      ok=psd(P);
    }
    if(ok)build(i+1);
   for(int x=s;x;x&=x-1){int j=__builtin_ctz(x);B[j]^=1<<i;++R[j];}
   B[i]^=s;
  }
  if(!s)break;
 }
}
void degrees(int i,int lower){
 if(i==f){if(!earlyPSD())return;int s=0;for(int a:D)s+=a;if(s&1)return;
  int capsum=(9-am)*f*(f-1)/2-3*s/2;
  for(int d:D)capsum-=(f-1-d)*(f-2-d)/2;
  if(capsum<m*(f-3)*(f-4)/2)return;
  R=D;B.assign(f,0);build(0);return;}
 for(int d=lower;d<=5;d++){D[i]=d;degrees(i+1,d);}
}
int main(){
 for(am=0;am<=1;am++)for(f=8;f<=11;f++){
  m=15-am-f;maskM=(1<<m)-1;af=(1<<f)-1;edges.clear();
  for(int i=0;i<f;i++)for(int j=i+1;j<f;j++)edges.push_back({i,j});
  D.resize(f);graphs=cross=solutions=0;degrees(0,0);
  cout<<"SUMMARY "<<am<<" "<<f<<" "<<m<<" "<<cross<<" "<<graphs<<" "<<solutions<<"\n"<<flush;
 }
}
