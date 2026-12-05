#include <bits/stdc++.h>
using namespace std; using U=uint64_t;using I=array<int,8>;
struct R {int r,s,n,H[8][8];vector<I> V; vector<pair<int,I>> Z,W;};
int dot(I const&a,I const&b){int z=0;for(int i=0;i<8;++i)z+=a[i]*b[i];return z;}
int rdot(I const&a,I const&b,int d){
 int z=2*dot(a,b);
 for(int i=0;i<d-2;i++)z-=a[i]*b[i+1]+b[i]*a[i+1];
 return z-a[2]*b[d-1]-b[2]*a[d-1];
}
struct Case {
 const R& d;vector<I> root;vector<int> typ;U A[64]{},G[64]{},S[4]{};I target{},cur{};
 U kept=0;unsigned long long visited=0;array<int,4> initial;int zNorm=0;
 Case(const R&r):d(r){}
 bool low(U chosen) {
  int need[64]{},k[64]{};vector<int> options[64];
  for(U u=chosen;u;u&=u-1){
   int i=__builtin_ctzll(u),eg=0;
   U nei=G[i]&chosen;
   for(U v=nei;v;v&=v-1){int j=__builtin_ctzll(v);eg+=__builtin_popcountll(G[j]&v&(v-1));}
   k[i]=6-2*typ[i];int mixed=73-k[i]/2-eg;
   if(mixed<0||mixed>7*k[i])return false;
   need[i]=max(2*mixed-7*k[i], mixed-k[i]*(k[i]-1)/2);
  }
  for(const auto &[copies,p]:d.W){
   int total=dot(target,p);
   if(!total||total>15)continue;
   // A nonzero E8 projection has norm >=2 and no low can touch a
   // second exceptional component; its mixed degree must be even.
   if(d.r==8 && total%2)continue;
   if(d.r==7 && total%2 && copies!=4)continue;
   U m=0;bool ok=true;
   for(U u=chosen;u;u&=u-1){
    int i=__builtin_ctzll(u),z=dot(root[i],p);
    if(z<0||z>1||(z&&!k[i])){ok=false;break;}
    if(z)m|=U(1)<<i;
   }
   if(!ok)continue;
   for(U u=m;u;u&=u-1){
    int i=__builtin_ctzll(u),z=__builtin_popcountll(G[i]&m);
    if(z>7){ok=false;break;}
   }
   if(!ok)continue;
   for(U u=m;u;u&=u-1){
    int i=__builtin_ctzll(u),z=__builtin_popcountll(G[i]&m);
    for(int j=0;j<min(copies,k[i]);j++)options[i].push_back(z);
   }
  }
  for(U u=chosen;u;u&=u-1){
   int i=__builtin_ctzll(u);auto &a=options[i];int c=k[i];
   if((int)a.size()<c)return false;
   sort(a.rbegin(),a.rend());if(accumulate(a.begin(),a.begin()+c,0)<need[i])return false;
  }
  return true;
 }
 bool dfs(U p,array<int,4> q,U chosen){
  visited++;
  int left=accumulate(q.begin(),q.end(),0);
  if(!left){if(cur!=target||!low(chosen))return false; for(U w=chosen;w;w&=w-1){int v=__builtin_ctzll(w); if(__builtin_popcountll(G[v]&chosen)!=10+2*typ[v])return false;}kept=chosen;return true;}
  for(int i=0;i<4;i++)if(__builtin_popcountll(p&S[i])<q[i])return false;

  for(U w=chosen;w;w&=w-1){
   int v=__builtin_ctzll(w), deg=10+2*typ[v], mn=__builtin_popcountll(G[v]&chosen), mx=mn;
   if(mn>deg)return false;
   for(int j=0;j<4;j++)mx+=min(q[j],__builtin_popcountll(G[v]&p&S[j]));
   if(mx<deg)return false;
  }
  for(int j=0;j<d.r;j++){
   int lo=cur[j],hi=cur[j];
   for(int h=0;h<4;h++){
    if(!q[h])continue;
    int n2=0,list[64];
    for(U u=p&S[h];u;u&=u-1)list[n2++]=root[__builtin_ctzll(u)][j];
    sort(list,list+n2);
    for(int k=0;k<q[h];k++){lo+=list[k];hi+=list[n2-1-k];}
   }
   if(target[j]<lo||target[j]>hi)return false;
  }
  int order[64],bound[64],n=0,color=0;
  for(U z=p;z;){
   ++color;
   for(U w=z;w;){
    int v=__builtin_ctzll(w);U bit=U(1)<<v;
    order[n]=v;bound[n++]=color;z^=bit;w&=~(bit|A[v]);
   }
  }
  for(int i=n-1;i>=0;i--){
   if(bound[i]<left)return false;
   int v=order[i];U bit=U(1)<<v;int t=typ[v];bool ok=true;
   for(U w=chosen&G[v];w&&ok;w&=w-1){
    int a=__builtin_ctzll(w);
    for(U u=w&(w-1);u;u&=u-1){
     int b=__builtin_ctzll(u);int cap=(G[a]>>b&1)?10:8;
     if(1+__builtin_popcountll(chosen&G[a]&G[b])>cap){ok=false;break;}
    }
   }
   if(q[t]&&ok){
    for(int j=0;j<d.r;j++)cur[j]+=root[v][j];
    q[t]--;if(dfs(p&A[v],q,chosen|bit))return true;q[t]++;
    for(int j=0;j<d.r;j++)cur[j]-=root[v][j];
   }
   p^=bit;
  }
  return false;
 }
};
int main(int argc,char**argv){
 assert(argc==4);map<int,R>D;ifstream in(argv[1]);R d;
 while(in>>d.r>>d.s>>d.n){
  for(int i=0;i<d.r;i++)for(int j=0;j<d.r;j++)in>>d.H[i][j];
  d.V.assign(d.n,{});for(auto &v:d.V)for(int i=0;i<d.r;i++)in>>v[i];D[d.r]=d;
 }
 for(int z=2;z<=3;z++){
  ifstream in(argv[z]);int r,sc,n;
  while(in>>r){if(z==2)in>>sc;in>>n;
   auto &ru=D.at(r);if(z==2)assert(sc==ru.s);
   for(int i=0;i<n;i++){
    int c;I w{};in>>c;for(int j=0;j<r;j++)in>>w[j];
    (z==2?ru.Z:ru.W).emplace_back(c,w);
   }
  }
 }
 int r,ns=0;
 set<tuple<int,int,int>> ok;
 while(cin>>r){
  auto &d=D.at(r);I t{},target{};
  for(int i=0;i<r;i++)cin>>t[i];
  for(int i=0;i<r;i++){int q=0;for(int j=0;j<r;j++)q+=2*d.H[i][j]*t[j];assert(q%d.s==0);target[i]=q/d.s;}
  int nq;cin>>nq;vector<array<int,4>> qs(nq);
  map<int,vector<array<int,4>>> by;
  for(auto &q:qs){for(int &v:q)cin>>v;by[accumulate(q.begin(),q.end(),0)].push_back(q);}
  vector<I> pool;vector<int> typ;
  for(const auto&v:d.V){int z=dot(v,t);if(6<=z&&z<=9){pool.push_back(v);typ.push_back(z-6);}}
  int pairs=0,tries=0;
  set<pair<vector<I>,int>> seen;
  for(const auto &[norm,z]:d.Z){
   int n=dot(z,target);auto it=by.find(n);
   if(it==by.end()||18*norm>(116+n)*d.s)continue;
   auto key=make_tuple(r,n,6*norm/d.s);
   if(ok.count(key))continue;
   vector<I> root;vector<int> ty;array<int,4> cap{};
   for(int i=0;i<(int)pool.size();i++)if(dot(z,pool[i])==1){root.push_back(pool[i]);ty.push_back(typ[i]);cap[typ[i]]++;}
   if((int)root.size()<n||!seen.emplace(root,norm).second)continue;
   pairs++;
   for(auto q:it->second){
    bool feasible=true;for(int i=0;i<4;i++)if(q[i]>cap[i])feasible=false;
    if(!feasible)continue;
    tries++;
    Case c(d);c.target=target;c.root=root;c.typ=ty;
    int m=root.size();assert(m<=64);
    for(int i=0;i<m;i++){
     c.S[ty[i]]|=U(1)<<i;
     for(int j=0;j<m;j++)if(i!=j){
      int v=rdot(root[i],root[j],r);
      if(v>=0)c.A[i]|=U(1)<<j;
      if(v==1)c.G[i]|=U(1)<<j;
     }
    }
    if(c.dfs(m==64?~U(0):(U(1)<<m)-1,q,0)){
     ok.insert(key);
     cout<<"YES "<<r<<" "<<n<<" "<<6*norm/d.s<<" "<<ns<<" "<<c.kept<<" "<<c.visited<<endl;
     break;
    }
   }
  }
  cerr<<ns++<<" "<<r<<" "<<pairs<<" "<<tries<<endl;
 }
 for(auto [r,m,z]:ok)cout<<"TYPE "<<r<<" "<<m<<" "<<z<<endl;
}
