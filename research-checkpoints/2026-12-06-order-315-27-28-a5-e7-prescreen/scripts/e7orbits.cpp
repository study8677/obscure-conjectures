#include <bits/stdc++.h>
using namespace std; using V=array<int,8>;using U=uint64_t;
int dot(const V&a,const V&b){return inner_product(a.begin(),a.end(),b.begin(),0);}
int main(){
 vector<V> roots;
 for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)for(int x:{-2,2})for(int y:{-2,2}){V a{};a[i]=x;a[j]=y;roots.push_back(a);}
 for(int s=0;s<256;s++)if(popcount((unsigned)s)%2==0){V a;for(int i=0;i<8;i++)a[i]=s>>i&1?1:-1;roots.push_back(a);}
 V u{0,0,0,0,0,0,2,2},o{0,0,0,0,0,0,2,-2};
 vector<V> E,N;for(auto x:roots)if(dot(x,u)==0){E.push_back(x);if(dot(x,o)==4)N.push_back(x);}
 assert(E.size()==126&&N.size()==32);
 U compat[32]{},adj[32]{};
 for(int i=0;i<32;i++)for(int j=0;j<32;j++)if(i!=j){int a=dot(N[i],N[j]);if(a==0||a==4)compat[i]|=U(1)<<j;if(a==4)adj[i]|=U(1)<<j;}

 int A[6][32]{},pos[32]{},sgn[32]{},p3[16]{},t=0;
 p3[0]=1;for(int i=1;i<16;i++)p3[i]=p3[i-1]*3;
 fill(pos,pos+32,-1);
 for(int i=0;i<32;i++)if(pos[i]<0){
  V z=o;for(int j=0;j<8;j++)z[j]-=N[i][j];
  int j=find(N.begin(),N.end(),z)-N.begin();assert(j<32&&pos[j]<0);
  pos[i]=pos[j]=t++;sgn[i]=1;sgn[j]=2;
 }
 assert(t==16);
 for(int i=0;i<32;i++)for(int k=0;k<6;k++){
  auto z=N[i];
  if(k<5)swap(z[k],z[k+1]);else z[0]*=-1,z[1]*=-1;
  A[k][i]=find(N.begin(),N.end(),z)-N.begin();assert(A[k][i]<32);
 }
 vector<bool> seen(3*p3[15]);
 auto key=[&](U C){int s=0;for(U x=C;x;x&=x-1){int i=countr_zero(x);s+=p3[pos[i]]*sgn[i];}return s;};
 auto orbit=[&](U C){
  int j=key(C);if(seen[j])return false;
  vector<U> Q={C};seen[j]=true;
  for(size_t i=0;i<Q.size();i++)for(int k=0;k<6;k++){
   U D=0;for(U x=Q[i];x;x&=x-1)D|=U(1)<<A[k][countr_zero(x)];
   j=key(D);if(!seen[j]){seen[j]=true;Q.push_back(D);}
  }
  return true;
 };
 for(int k:{12,14,16,18}){
  int m=28-k,T=(472-k)/2; array<long long,4> stat{};
  function<void(U,U)> go=[&](U C,U R){
   if(popcount(C)+popcount(R)<m)return;
   if(popcount(C)==m){
    stat[0]++;
    int th=0,def=0,maxone=0;
    for(auto x=C;x;x&=x-1){int i=countr_zero(x),co=popcount(C&adj[i]);th+=co;def+=max(0,19-co-k);maxone+=min(k,19-co);}
    th/=2;
    if(T<th||T>th+15*k){stat[1]++;return;}
    if(def+3*k>60){stat[2]++;return;}
    if(maxone<max(2*(T-th)-15*k,T-th-k*(k-1)/2)){stat[3]++;return;}
    if(orbit(C))cout<<k<<" "<<C<<"\n";return;
   }
   for(U S=R;S;){int i=countr_zero(S);S&=S-1;go(C|(U(1)<<i),S&compat[i]);}
  };
  go(0,(U(1)<<32)-1);
  cerr<<k;for(auto x:stat)cerr<<" "<<x;cerr<<"\n";
 }
}
