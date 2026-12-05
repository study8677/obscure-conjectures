#include <bits/stdc++.h>
using namespace std;using U=unsigned;
int need,Elo,Ehi,n;U adj[32],bad[32];uint64_t accepted;
void find(U can,U used,int k,int e){
 if(k==0){
    if(e<Elo||e>Ehi)return;
    for(U a=used;a;a&=a-1){
      int i=__builtin_ctz(a);
      if(__builtin_popcount(adj[i]&used)>16)return;
      for(U b=a&(a-1);b;b&=b-1){
        int j=__builtin_ctz(b);bool isedge=(adj[i]>>j)&1;
        if(__builtin_popcount(adj[i]&adj[j]&used)+1>(isedge?16:15))return;
      }
    }
    ++accepted;return;
 }
 if(__builtin_popcount(can)<k||e>Ehi||e+16*k<Elo)return;
 int i=__builtin_ctz(can);U bit=1u<<i,v=can^bit;
 int d=__builtin_popcount(used&adj[i]);
 if(d<=16)find(v&~bad[i],used|bit,k-1,e+d);
 find(v,used,k,e);
}
int main(int argc,char**argv){
 if(argc!=4)return 2;need=atoi(argv[1]);Elo=atoi(argv[2]);Ehi=atoi(argv[3]);
 int q;cin>>q;while(q--){string t,m;int orb;cin>>t>>m>>orb>>n;accepted=0;
 for(int i=0;i<n;i++)cin>>adj[i];for(int i=0;i<n;i++)cin>>bad[i];
 find((1u<<n)-1,0,need,0);cout<<t<<' '<<m<<' '<<orb<<' '<<n<<' '<<accepted<<'\n';}
}
