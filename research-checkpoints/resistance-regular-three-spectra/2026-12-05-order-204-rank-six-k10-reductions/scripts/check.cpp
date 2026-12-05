#include <bits/stdc++.h>
using namespace std;using U=unsigned;using I=long long;
constexpr int K=10, NEED=12, TRI=145, LO=TRI-12*K;
bool cap_stop=false;
struct Case{
 int n,m,sc,chosen[K],cn[32],deg[K],indeg[32],group[K],sign[K];
 U adj[32]{},bad[32]{},a[K]{},chk[K]{},cap15=0;
 I R[K][K]{};
 vector<U> allow,one;
 vector<int> diag;
 vector<U> suf;
 vector<vector<int>> B;
 uint64_t count=0,good=0,maxopts=0,outer=0,orbit_size=0;
 vector<bool> seen;
 vector<array<array<U,512>,3>> perms;
 bool first(U s){
    if(seen[s])return false;
    vector<U> todo{s};seen[s]=true;
    for(size_t j=0;j<todo.size();j++){
      U v=todo[j];
      for(const auto &a:perms){
        U w=a[0][v&511]|a[1][(v>>9)&511]|a[2][v>>18];
        if(!seen[w]){seen[w]=true;todo.push_back(w);}
      }
    }
    orbit_size=todo.size();
    return true;
 }
 bool psd(int end){
    I M[K][K]{};for(int i=0;i<end;i++)for(int j=0;j<end;j++)M[i][j]=R[i][j];
    I prev=1;
    for(int i=0;i<end;i++){
      if(M[i][i]<0)return false;
      if(!M[i][i]){
        for(int j=i+1;j<end;j++)if(M[i][j])return false;
        continue;
      }
      for(int j=i+1;j<end;j++)for(int k=j;k<end;k++){
        I num=M[i][i]*M[j][k]-M[i][j]*M[i][k];
        if(num%prev)throw runtime_error("nonintegral Schur step");
        M[j][k]=M[k][j]=num/prev;
      }
      prev=M[i][i];
    }
    return true;
 }
 static int pc(U z){return __builtin_popcount(z);}
 bool possible_tail(U s,int e,int cross,int lc,int t,const vector<pair<int,int>>& choices,int from);
 bool grouped(U s,int e,int cross,int lc,int t,const vector<pair<int,int>>& choices,int from){
   int g=0;for(int j=0;j<t;j++)g=max(g,group[j]+1);
   for(int h=0;h<=g;h++)for(int sign0:{1,-1}){
      if(h==g&&sign0==-1)continue;
      group[t]=h;sign[t]=sign0;U mask=0;int how=0;bool ok=true;
      for(int j=0;j<t;j++){
          int v=B[chosen[t]][chosen[j]]+(group[j]==h?sign[j]*sign0:0);
          if(v<0||v>1||(v&&pc(chk[j])+deg[j]>=12)){ok=false;break;}
          if(v){mask|=1u<<j;how++;}
      }
      if(!ok||pc(chk[t])+how>12)continue;
      for(int j=0;j<t;j++){
          int c=1+pc(chk[t]&chk[j])+pc(mask&a[j]);
          if(c>9+int((mask>>j)&1)){ok=false;break;}
      }
      if(!ok)continue;
      a[t]=mask;deg[t]=how;
      for(U z=mask;z;z&=z-1){int j=__builtin_ctz(z);a[j]|=1u<<t;deg[j]++;}
      if(t<K-1){
         if(possible_tail(s,e,cross,lc+how,t+1,choices,from))return true;
      }else if(cross+lc+how+e==TRI){
        for(U u=s;u&&ok;u&=u-1)for(U v=u&(u-1);v;v&=v-1){
          int i=__builtin_ctz(u),j=__builtin_ctz(v);U bits=(1u<<i)|(1u<<j);
          int c=pc(adj[i]&adj[j]&s)+1;
          for(int k=0;k<K;k++)c+=(chk[k]&bits)==bits;
          if(c>((adj[i]>>j&1)?15:12)){ok=false;break;}
        }
        if(ok)return true;
      }
      for(U z=mask;z;z&=z-1){int j=__builtin_ctz(z);a[j]^=1u<<t;deg[j]--;}
      a[t]=0;deg[t]=0;
   }
   return false;
 }
 bool wire(U s,int e,int cross,int lc,int t,const vector<pair<int,int>>& choices,int from,int prev,int taken){
    if(prev==t){
      if(!psd(t+1))return false;
      if(t==K-1){
        if(cross+lc+taken+e!=TRI)return false;
        for(U u=s;u;u&=u-1)for(U v=u&(u-1);v;v&=v-1){
          int i=__builtin_ctz(u),j=__builtin_ctz(v);U bits=(1u<<i)|(1u<<j);
          int c=pc(adj[i]&adj[j]&s)+1;
          for(int k=0;k<K;k++)c+=(chk[k]&bits)==bits;
          if(c>((adj[i]>>j&1)?15:12))return false;
        }
        return true;
      }
      return possible_tail(s,e,cross,lc+taken,t+1,choices,from);
    }
    for(int x=0;x<2;x++){
      I f=x*sc-B[chosen[t]][chosen[prev]];
      if(f*f>R[t][t]*R[prev][prev])continue;
      if(x && (pc(chk[t])+deg[t]>=12|| pc(chk[prev])+deg[prev]>=12))continue;
      int cn=1+pc(chk[t]&chk[prev])+pc(a[t]&a[prev]);
      if(cn>9+x)continue;
      if(x)a[t]|=1u<<prev,a[prev]|=1u<<t,deg[t]++,deg[prev]++;
      R[t][prev]=R[prev][t]=f;
      if(wire(s,e,cross,lc,t,choices,from,prev+1,taken+x))return true;
      if(x)a[t]^=1u<<prev,a[prev]^=1u<<t,deg[t]--,deg[prev]--;
    }
    return false;
 }
 void check(U s,int e){
    if(e<LO||e>TRI)return;
    cap15=0;int slack=0;
    for(U u=s;u;u&=u-1){
      int i=__builtin_ctz(u),k=pc(adj[i]&s);indeg[i]=k;
      if(k>15)return;if(k==15)cap15|=1u<<i;
      slack+=max(0,15-K-k);cn[i]=0;
    }
    if(slack>30-2*K)return;
    for(U u=s;u;u&=u-1)for(U v=u&(u-1);v;v&=v-1){
      int i=__builtin_ctz(u),j=__builtin_ctz(v);
      if(pc(adj[i]&adj[j]&s)+1>((adj[i]>>j&1)?15:12))return;
    }
    if(!first(s))return;
    ++outer;
    vector<pair<int,int>> opts;
    for(int j=0;j<m;j++)if(!(s&~allow[j])&&!(one[j]&cap15)&&pc(s&one[j])<=12)opts.push_back({pc(s&one[j]),j});
    if(opts.empty())return;
    maxopts=max(maxopts,(uint64_t)opts.size());
    sort(opts.begin(),opts.end(),greater<>());
    if(e+K*opts.front().first+K*(K-1)/2<TRI)return;
    suf.assign(opts.size()+1,0);for(int i=(int)opts.size()-1;i>=0;i--)suf[i]=suf[i+1]|one[opts[i].second];
    fill(a,a+K,0);fill(deg,deg+K,0);++count;
    if(possible_tail(s,e,0,0,0,opts,0))good+=orbit_size;
 }
 void step(U u,U s,int m,int e){
   if(cap_stop&&good)return; if(!m){check(s,e);return;}
   if(pc(u)<m||e>TRI||e+m*15<LO)return;
   int i=__builtin_ctz(u);U bit=1u<<i,v=u^bit;int t=pc(adj[i]&s);
   if(t<=15)step(v&~bad[i],s|bit,m-1,e+t);
   step(v,s,m,e);
 }
};
bool Case::possible_tail(U s,int e,int cross,int lc,int t,const vector<pair<int,int>>& choices,int from){
 int rest=K-t,possible_low=K*(K-1)/2-t*(t-1)/2;
 if(from==(int)choices.size()||e+cross+lc>TRI||e+cross+lc+rest*choices[from].first+possible_low<TRI)return false;
 int budget=0;
 for(U u=s&suf[from];u;u&=u-1){int v=__builtin_ctz(u);budget+=min(rest,15-((int)pc(adj[v]&s))-cn[v]);}
 int x= min(budget,rest*choices[from].first);
 if(2*e+12*K+cross+x<2*TRI)return false;

 for(int h=from;h<(int)choices.size();h++){
   auto [k,j]=choices[h];
   if(e+cross+lc+rest*k+possible_low<TRI)break;
   bool valid=true;U x=one[j]&s;
   for(U u=x;u;u&=u-1){int v=__builtin_ctz(u);if(indeg[v]+cn[v]+1>15){valid=false;break;}}
   if(!valid)continue;
   chosen[t]=j;chk[t]=x;R[t][t]=diag[j];
   for(U u=x;u;u&=u-1)++cn[__builtin_ctz(u)];
   if(sc==1 ? grouped(s,e,cross+k,lc,t,choices,h) : wire(s,e,cross+k,lc,t,choices,h,0,0))return true;
   for(U u=x;u;u&=u-1)--cn[__builtin_ctz(u)];
 }
 return false;
}
int main(int argc,char**argv){cap_stop=argc>1;int q;cin>>q;while(q--){string t,m;int o,p;Case c;cin>>t>>m>>o>>c.n>>c.m>>c.sc>>p;
 for(int i=0;i<c.n;++i)cin>>c.adj[i];for(int i=0;i<c.n;++i)cin>>c.bad[i];
 c.allow.resize(c.m);c.one.resize(c.m);c.diag.resize(c.m);
 for(int i=0;i<c.m;i++)cin>>c.allow[i]>>c.one[i]>>c.diag[i];
 c.B.assign(c.m,vector<int>(c.m));for(auto&p:c.B)for(auto&x:p)cin>>x;
 if(c.sc==1)for(int x:c.diag)if(x!=1)throw runtime_error("expected unit residual");
 c.perms.resize(p);
 for(auto &a:c.perms){
   vector<int> j(c.n);for(auto &x:j)cin>>x;
   auto k=j;sort(k.begin(),k.end());for(int i=0;i<c.n;i++)if(k[i]!=i)throw runtime_error("bad permutation");
   for(int i=0;i<c.n;i++)for(int v=0;v<c.n;v++){
      if(((c.adj[i]>>v)&1)!=((c.adj[j[i]]>>j[v])&1))throw runtime_error("bad adjacency action");
      if(((c.bad[i]>>v)&1)!=((c.bad[j[i]]>>j[v])&1))throw runtime_error("bad incompatibility action");
   }
   for(int b=0;b<3;b++)for(unsigned x=0;x<512;x++){
      U w=0;for(unsigned z=x;z;z&=z-1){int i=9*b+__builtin_ctz(z);if(i<c.n)w|=1u<<j[i];}a[b][x]=w;
   }
 }
 c.seen.assign(1u<<c.n,false);c.step((1u<<c.n)-1,0,NEED,0);
 cout<<t<<' '<<m<<' '<<o<<' '<<c.n<<' '<<c.outer<<' '<<c.count<<' '<<c.maxopts<<' '<<c.good<<endl;}}
