#include <bits/stdc++.h>
using namespace std;using U=uint64_t;using I=array<int,8>;
struct RData {int r,sc,n,H[8][8];vector<I> V;};
struct Case {
 RData d; int n,k[8],target[8];I cur{};
 vector<I> roots; U A[64]{},G[64]{},S[3]{},sol=0;
 uint64_t visited=0;
 int dot(I a,I b){
  int z=0;for(int i=0;i<d.r;i++)z+=2*a[i]*b[i];
  for(int i=0;i<d.r-2;i++)z-=a[i]*b[i+1]+b[i]*a[i+1];
  z-=a[2]*b[d.r-1]+b[2]*a[d.r-1];return z;
 }
 bool dfs(U p,array<int,3> q,U chosen){
  visited++;
  int left=q[0]+q[1]+q[2];
  if(!left){
   for(int i=0;i<d.r;i++)if(cur[i]!=target[i])return false;
   sol=chosen;return true;
  }
  for(int i=0;i<3;i++)if(__builtin_popcountll(p&S[i])<q[i])return false;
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
   int v=order[i];U bit=U(1)<<v;
   int t=(S[0]&bit)?0:(S[1]&bit)?1:2;
   bool ok=true;
   for(U w=chosen&G[v];w&&ok;w&=w-1){
    int a=__builtin_ctzll(w);
    for(U u=w&(w-1);u;u&=u-1){
     int b=__builtin_ctzll(u);
     int cap=(G[a]>>b&1)?19:14;
     if(1+__builtin_popcountll(chosen&G[a]&G[b])>cap){ok=false;break;}
    }
   }
   if(q[t]&&ok){
    for(int j=0;j<d.r;j++)cur[j]+=roots[v][j];
    q[t]--;if(dfs(p&A[v],q,chosen|bit))return true;q[t]++;
    for(int j=0;j<d.r;j++)cur[j]-=roots[v][j];
   }
   p^=bit;
  }
  return false;
 }
};
int main(){
 map<int,RData>D;ifstream in("order208-exceptional-components.in");RData d;
 while(in>>d.r>>d.sc>>d.n){
  for(int i=0;i<d.r;i++)for(int j=0;j<d.r;j++)in>>d.H[i][j];
  d.V.assign(d.n,{});
  for(auto&a:d.V)for(int i=0;i<d.r;i++)in>>a[i];
  D[d.r]=d;
 }
 int r,x,y,z,norm,opts,idx=0;
 while(cin>>r>>norm>>x>>y>>z){
  Case c;c.d=D.at(r);
  for(int i=0;i<r;i++)cin>>c.k[i];
  bool integral=true;
  for(int i=0;i<r;i++){
   int t=0;for(int j=0;j<r;j++)t+=c.d.H[i][j]*c.k[j];
   if(t%c.d.sc)integral=false;
   c.target[i]=t/c.d.sc;
  }
  for(auto a:c.d.V){
   int t=0;for(int i=0;i<r;i++)t+=a[i]*c.k[i];
   if(t!=13&&t!=15&&t!=17)continue;
   c.S[(t-13)/2]|=U(1)<<c.roots.size(); c.roots.push_back(a);
  }
  c.n=c.roots.size();assert(c.n==x+y+z&&c.n<=64);
  for(int i=0;i<c.n;i++)for(int j=0;j<c.n;j++)if(i!=j){
   int v=c.dot(c.roots[i],c.roots[j]);if(v>=0)c.A[i]|=U(1)<<j;
   if(v==1)c.G[i]|=U(1)<<j;
  }
  cin>>opts;
  for(int j=0;j<opts;j++){
   array<int,3> q{}; cin>>q[0]>>q[1]>>q[2];c.visited=0;c.sol=0;
   bool skip=false;
   if(r==8&&norm==338&&q==array<int,3>{26,0,0}){
    I t{};bool b=integral;
    for(int u=0;u<r;u++){if(c.target[u]%13)b=false;t[u]=c.target[u]/13;}
    if(b&&find(c.d.V.begin(),c.d.V.end(),t)!=c.d.V.end()){
     assert(c.n==56);
     int pairs=0;
     for(auto v:c.roots){
      I w{};for(int i=0;i<r;i++)w[i]=t[i]-v[i];
      assert(find(c.roots.begin(),c.roots.end(),w)!=c.roots.end());
      assert(c.dot(v,w)==-1);
      pairs+=(v<w);
     }
     assert(pairs==28 && 2*(2*(pairs-q[0])+1)==10 && 10<17);
     skip=true;
    }
   }
   bool exists=false;
   if(integral&&!skip)exists=c.dfs(c.n==64?~U(0):(U(1)<<c.n)-1,q,0);
   cout<<idx<<' '<<r<<' '<<norm<<' '<<q[0]<<' '<<q[1]<<' '<<q[2]<<' '<<c.visited<<' '<<(skip?2:exists?1:0)<<' '<<c.sol<<endl;
  }
  idx++;
 }
}
