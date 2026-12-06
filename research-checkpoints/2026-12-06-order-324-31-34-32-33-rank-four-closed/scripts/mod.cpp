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
  for(int p:{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47})if(impossible(C,e,p)){p0=p;break;}
  if(p0)closed[p0]++;else{cout<<ln<<'\n';remaining++;}
  base++;
 }
 cerr<<base<<" bases; "<<remaining<<" remain; mod certificate counts";
 for(auto [p,k]:closed)cerr<<' '<<p<<':'<<k;
 cerr<<'\n';
}
