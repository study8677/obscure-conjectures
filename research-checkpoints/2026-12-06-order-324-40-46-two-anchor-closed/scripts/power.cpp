#include <bits/stdc++.h>
using namespace std;
using I=long long;
using W=array<I,16>;
int mod(I n,int p){int r=n%p;return r<0?r+p:r;}
W code(int t,const array<I,4>& k){
 W w{};w[t]=1;
 for (int i=0;i<4;i++)w[2+i]=k[i];
 int s=6;
 for(int i=0;i<4;i++)for(int j=i;j<4;j++)w[s++]=k[i]*k[j];
 return w;
}
bool impossible(const vector<W>& C,const W& e,int p){
 array<array<int,16>,16> V{};
 array<bool,16> have{};
 auto add=[&](const W& in,bool ins){
  array<int,16> w{};for(int i=0;i<16;i++)w[i]=mod(in[i],p);
  for(int i=0;i<16;i++)if(w[i]){
   if(!have[i]){
    if(!ins)return true;
    int ar=1;while(ar*w[i]%p!=1)ar++;
    for(int j=i;j<16;j++)V[i][j]=ar*w[j]%p;
    have[i]=true;return false;
   }
   int ar=w[i];
   for(int j=i;j<16;j++)w[j]=mod(w[j]-ar*V[i][j],p);
  }
  return false;
 };
 for(auto& x:C)add(x,true);
 return add(e,false);
}
bool impossible_power(const vector<W>& C,const W& e,int p,int k){
 int q=1;for(int i=0;i<k;i++)q*=p;
 int n=C.size();
 vector<vector<int>> X(16,vector<int>(n+1));
 for(int i=0;i<16;i++){
  for(int j=0;j<n;j++)X[i][j]=mod(C[j][i],q);
  X[i][n]=mod(e[i],q);
 }
 int r=0;
 for(;r<min(n,16);r++){
  int v=q,ai=-1,aj=-1;
  for(int i=r;i<16&&v>1;i++)for(int j=r;j<n&&v>1;j++)if(X[i][j]){
   int possibly=1,x=X[i][j];
   while(x%p==0){possibly*=p;x/=p;}
   if(possibly<v){v=possibly;ai=i;aj=j;}
  }
  if(ai<0)break;
  swap(X[ai],X[r]);for(int i=r;i<16;i++)swap(X[i][aj],X[i][r]);
  int inv=1,piv=X[r][r]/v;while(inv*piv%q!=1)inv++;
  for(int j=r;j<=n;j++)X[r][j]=mod(X[r][j]*inv,q);
  if(X[r][n]%v)return true;
  for(int i=r+1;i<16;i++){
   int ar=X[i][r]/v;
   for(int j=r+1;j<=n;j++)X[i][j]=mod(X[i][j]-ar*X[r][j],q);
   X[i][r]=0;
  }
  // Remaining columns can be cleared in pivot row by subtracting
  // multiples of the pivot column; this does not change other rows.
 }
 for(;r<16;r++)if(X[r][n])return true;
 return false;
}
int main(int argc,char**argv){
 if(argc!=4)return 1;
 I L=atoll(argv[1]), H=atoll(argv[2]), D=atoll(argv[3]);
 array<array<I,4>,4> A{};
 I base=0,remaining=0;map<int,I> closed;
 string ln;
 while(getline(cin,ln)){
  istringstream in(ln);
  for(auto& r:A)for(I& x:r)if(!(in>>x))return 2;
  I det,k,m,n;if(!(in>>det>>k>>m>>n))return 3;vector<W> C;
  W e{};e[0]=L;e[1]=H;int sh=6;
  for(int i=0;i<4;i++)for(int j=i;j<4;j++)e[sh++]=D*A[i][j];
  for(int i=0;i<4;i++)C.push_back(code(i>=k,A[i]));
  for(int t:{0,1})for(I j=0;j<(t?n:m);j++){
   array<I,4>w;for(I& x:w)if(!(in>>x))return 4;
   C.push_back(code(t,w));
  }
  I junk;if(in>>junk)return 5;
  int p0=0;
  for(auto [p,k]:vector<pair<int,int>>{{2,6},{3,4},{5,3},{7,2},{11,2},{13,2}})if(impossible_power(C,e,p,k)){p0=p;break;}
  if(p0)closed[p0]++;else{cout<<ln<<'\n';remaining++;}
  base++;
 }
 cerr<<base<<" bases; "<<remaining<<" remain; mod certificate counts";
 for(auto [p,k]:closed)cerr<<' '<<p<<':'<<k;
 cerr<<'\n';
}
