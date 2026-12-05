#include <bits/stdc++.h>
using namespace std;using U=unsigned;
struct Case{
 int n;U adj[32],bad[32];vector<pair<U,U>> states;vector<vector<int>> opt;
 uint64_t num=0,loc=0,good=0;
 static int pop(U x){return __builtin_popcount(x);}
 void check(U s,int e){
  if(e<54||e>70)return; ++num;
  int slack=0,q=0; U d10=0,d9=0,d8=0;
  for(U u=s;u;u&=u-1){
    int i=__builtin_ctz(u),k=pop(adj[i]&s);U b=1u<<i;
    if(k>10)return;
    slack+=max(0,8-k);q+=k>=8;
    if(k==10)d10|=b;
    if(k==9)d9|=b;
    if(k==8)d8|=b;
  }
  if(slack>6||q<7)return;
  for(U u=s;u;u&=u-1)for(U v=u&(u-1);v;v&=v-1) {
    int i=__builtin_ctz(u),j=__builtin_ctz(v);
    if(pop(adj[i]&adj[j]&s)+1>((adj[i]>>j&1)?10:9))return;
  }
  ++loc;bool found=false;
  vector<int> xs[9];vector<U> mask(states.size());
  for(int i=0;i<(int)states.size();++i){
    auto [allow,one]=states[i];
    if(s&~allow)continue;
    U m=s&one;if(m&d10)continue;
    int k=pop(m);if(k>8)continue;
    xs[k].push_back(i);mask[i]=m;
  }
  for(int delta=0;delta<=1;++delta)for(int a=0;a<=8-delta;++a){
   int b=70-e-delta-a;if(b<a||b>8-delta||b<0)continue;
   for(int i:xs[a])for(int j:xs[b]){
    if(!(opt[i][j]>>delta&1))continue;
    U x=mask[i],y=mask[j],both=x&y;
    if(both&d9)continue;
    if(pop(both)+1>8-delta)continue;
    if(pop(d10)+pop(d9&(x|y))+pop(d8&both)<7)continue;
    bool ok=true;
    for(U u=s;u&&ok;u&=u-1)for(U v=u&(u-1);v;v&=v-1){
      int i=__builtin_ctz(u),j=__builtin_ctz(v);U p=(1u<<i)|(1u<<j);
      int c=pop(adj[i]&adj[j]&s)+1+((x&p)==p)+((y&p)==p);
      if(c>((adj[i]>>j&1)?10:9)){ok=false;break;}
    }
    if(ok){found=true;goto done;}
   }
  }
 done:if(found)++good;
 }
 void step(U can,U used,int need,int e){
   if(!need){check(used,e);return;}
   if(pop(can)<need||e>70||e+need*10<54)return;
   int i=__builtin_ctz(can);U bit=1u<<i,tail=can^bit;int k=pop(adj[i]&used);
   if(k<=10)step(tail&~bad[i],used|bit,need-1,e+k);
   step(tail,used,need,e);
 }
};
int main(){int q;cin>>q;while(q--){string t,m;int orbit,p,s;Case c;cin>>t>>m>>orbit>>c.n>>p>>s;for(int i=0;i<c.n;++i)cin>>c.adj[i];for(int i=0;i<c.n;++i)cin>>c.bad[i];c.states.resize(s);for(auto&[a,b]:c.states)cin>>a>>b;c.opt.assign(s,vector<int>(s));while(p--){int a,b,d;cin>>a>>b>>d;c.opt[a][b]|=1<<d;c.opt[b][a]|=1<<d;}c.step((1u<<c.n)-1,0,13,0);cout<<t<<' '<<m<<' '<<orbit<<' '<<c.n<<' '<<c.num<<' '<<c.loc<<' '<<c.good<<endl;}}
