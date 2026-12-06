#include <bits/stdc++.h>
using namespace std; using V=array<int,8>;using U=uint64_t;
int dot(const V&a,const V&b){return inner_product(a.begin(),a.end(),b.begin(),0);}
int main(){
 vector<V> roots;
 for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)for(int x:{-2,2})for(int y:{-2,2}){V a{};a[i]=x;a[j]=y;roots.push_back(a);}
 for(int s=0;s<256;s++)if(popcount((unsigned)s)%2==0){V a;for(int i=0;i<8;i++)a[i]=s>>i&1?1:-1;roots.push_back(a);}
 V v{0,0,0,0,0,2,-2,0};V u{0,0,0,0,0,0,2,2},o{2,2,0,0,0,0,0,0};
 vector<V> E,N;for(auto x:roots)if(dot(x,u)==0&&dot(x,v)==0){E.push_back(x);if(dot(x,o)==4)N.push_back(x);}
 assert(E.size()==72&&N.size()==20);
 U compat[32]{},adj[32]{};
 for(int i=0;i<20;i++)for(int j=0;j<20;j++)if(i!=j){int a=dot(N[i],N[j]);if(a==0||a==4)compat[i]|=U(1)<<j;if(a==4)adj[i]|=U(1)<<j;}
 for(int k:{18}){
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
    cout<<k<<" "<<C<<"\n";return;
   }
   for(U S=R;S;){int i=countr_zero(S);S&=S-1;go(C|(U(1)<<i),S&compat[i]);}
  };
  go(0,(U(1)<<20)-1);
  cerr<<k;for(auto x:stat)cerr<<" "<<x;cerr<<"\n";
 }
}
