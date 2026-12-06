#include <algorithm>
#include <array>
#include <vector>
#include <iostream>
#include <map>
#include <cassert>
#include <cmath>
using namespace std;
using L=long long;
using M=array<array<L,6>,6>;
L det(M a,int n){
 L p=1;int sign=1;
 for(int k=0;k<n-1;k++){
  int j=k;while(j<n&&!a[j][k])j++;
  if(j==n)return 0;
  if(j!=k){swap(a[j],a[k]);sign=-sign;}
  for(int i=k+1;i<n;i++)for(int l=k+1;l<n;l++){
   L v=a[i][l]*a[k][k]-a[i][k]*a[k][l];assert(v%p==0);a[i][l]=v/p;
  }
  p=a[k][k];
 }
 return a[n-1][n-1]*sign;
}
bool psd(const M &a,int n, bool all){
 M b{};
 int max=(1<<n)-1;
 for(int mask=1;mask<=max;mask++){
  if(!all && !(mask>>(n-1)))continue;
  int r=0;
  for(int i=0;i<n;i++)if(mask>>i&1){
   int c=0;
   for(int j=0;j<n;j++)if(mask>>j&1)b[r][c++]=a[i][j];
   r++;
  }
  if(det(b,r)<0)return false;
 }
 return true;
}
M adj(const M &a){
 M b{}, c{};
 for(int i=0;i<5;i++)for(int j=0;j<5;j++){
  int r=0;
  for(int l=0;l<5;l++)if(l!=i){
   int s=0;
   for(int k=0;k<5;k++)if(k!=j)c[r][s++]=a[l][k];
   r++;
  }
  b[j][i]=((i+j)%2?-1:1)*det(c,4);
 }
 return b;
}
bool possible(const M &B, M m,L detG,int s, bool residual){
 array<int,4> I{};int z=0;
 for(int j=0;j<5;j++)if(j!=s)I[z++]=j;
 const L A=B[s][s];
 for(int id=0;id<1296;id++){
  int ii=id;array<int,5>x{};
  L f=-12*detG,c=0;
  for(int j:I){ x[j]=ii%6-4;ii/=6;c+=2*x[j]*B[j][s];}
  for(int j:I)for(int k:I)f+=x[j]*x[k]*B[j][k];
  for(int t=4;t<=14;t++){
   if((A*t+c)*t+f!=0)continue;
   if(!residual)return true;
   x[s]=t;
   for(int j=0;j<5;j++)m[5][j]=m[j][5]=60*(j==s)-16-5*x[j];
   m[5][5]=44;
   if(psd(m,6,false))return true;
  }
 }
 return false;
}
int main(){
 array<int,5>a={0,1,2,3,4};vector<array<int,5>> P;
 do P.push_back(a);while(next_permutation(a.begin(),a.end()));
 int E[5][5]={};int c=0;
 for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)E[i][j]=E[j][i]=c++;
 map<int,int> hist;
 for(int code=0;code<(1<<20);code++){
  int d[5]={};M G{},M0{};
  for(int i=0;i<5;i++){
   G[i][i]=18;M0[i][i]=14;
   for(int j=i+1;j<5;j++){
    int z=(code>>(2*E[i][j]))&3;d[i]+=z;d[j]+=z;
    G[i][j]=G[j][i]=z-4;
    M0[i][j]=M0[j][i]=4-5*z;
   }
  }
  if(!is_sorted(d,d+5))continue;
  bool canonical=true;
  for(const auto &p:P){
   bool ok=true;for(int i=0;i<5;i++)if(d[i]!=d[p[i]]){ok=false;break;}
   if(!ok)continue;
   int w=0;
   for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)
    w|=((code>>(2*E[p[i]][p[j]]))&3)<<(2*E[i][j]);
   if(w<code){canonical=false;break;}
  }
  if(!canonical)continue;
  hist[0]++;
  if(!psd(M0,5,true))continue;
  hist[1]++;
  L D=det(G,5);assert(D>0);M co=adj(G);
  bool ok=true;
  for(int s=0;s<5;s++)if(!possible(co,M0,D,s,false)){ok=false;break;}
  if(!ok)continue;
  hist[2]++;
  int fail=-1;
  for(int s=0;s<5;s++)if(!possible(co,M0,D,s,true)){ok=false;fail=s;break;}
  cout<<"LATTICE "<<code<<" "<<D<<" "<<fail<<"\n";
  if(!ok)continue;
  hist[3]++;
  cout<<"OPEN "<<code<<" "<<D<<"\n";
 }
 for(int i=0;i<4;i++)cout<<i<<" "<<hist[i]<<"\n";
}
