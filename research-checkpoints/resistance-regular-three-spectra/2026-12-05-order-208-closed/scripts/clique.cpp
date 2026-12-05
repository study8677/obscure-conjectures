#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
struct RData {int r,sc,n,H[8][8];vector<array<int,8>> V;};
struct Case {
 RData d; int which,n,k[8],sum[8],target[8],x,y;
 array<int,8> cur{};vector<array<int,8>> roots;
 U A[64]{},S=0;
 uint64_t visited=0,solutions=0;
 int dot(array<int,8> a,array<int,8> b){
  int z=0;for(int i=0;i<d.r;i++)z+=2*a[i]*b[i];
  for(int i=0;i<d.r-2;i++)z-=a[i]*b[i+1]+b[i]*a[i+1];
  z-=a[2]*b[d.r-1]+b[2]*a[d.r-1];return z;
 }
 void dfs(U p,int leftx,int lefty,U chosen){
  visited++;
  int left=leftx+lefty;
  if(!left){
   for(int i=0;i<d.r;i++)if(cur[i]!=target[i])return;
   ++solutions;cout<<"witness "<<which<<' '<<x<<' '<<y<<' '<<chosen<<'\n';return;
  }
  if(__builtin_popcountll(p&S)<leftx || __builtin_popcountll(p&~S)<lefty)return;
  // A greedy coloring into independent sets bounds the clique size.
  int order[64],bound[64],n=0,color=0;
  for(U q=p;q;){
   ++color;
   for(U z=q;z;){
    int v=__builtin_ctzll(z);U bit=U(1)<<v;
    order[n]=v;bound[n++]=color;q^=bit;z&=~(bit|A[v]);
   }
  }
  for(int i=n-1;i>=0;i--){
   if(bound[i]<left)return;
   int v=order[i];U bit=U(1)<<v;
   bool first=S&bit;
   if((first&&leftx)||(!first&&lefty)){
    for(int j=0;j<d.r;j++)cur[j]+=roots[v][j];
    dfs(p&A[v],leftx-first,lefty-!first,chosen|bit);
    for(int j=0;j<d.r;j++)cur[j]-=roots[v][j];
   }
   p^=bit;
  }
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
 int r,p,q,norm,opts,idx=0;
 while(cin>>r>>norm>>p>>q){
  Case c;c.d=D.at(r);c.which=idx++;
  for(int i=0;i<r;i++)cin>>c.k[i];
  bool integral=true;
  for(int i=0;i<r;i++){
   int z=0;for(int j=0;j<r;j++)z+=c.d.H[i][j]*c.k[j];
   if(z%c.d.sc)integral=false;
   c.target[i]=z/c.d.sc;
  }
  for(auto a:c.d.V){
   int z=0;for(int i=0;i<r;i++)z+=a[i]*c.k[i];
   if(z!=13&&z!=15)continue;
   if(z==13)c.S|=U(1)<<c.roots.size();
   c.roots.push_back(a);
  }
  c.n=c.roots.size();assert(c.n==p+q&&c.n<=64);
  for(int i=0;i<c.n;i++)for(int j=0;j<c.n;j++)
   if(i!=j&&c.dot(c.roots[i],c.roots[j])>=0)c.A[i]|=U(1)<<j;
  cin>>opts;
  for(int i=0;i<opts;i++){
   cin>>c.x>>c.y;c.visited=c.solutions=0;
   if(c.which==4){
    assert(integral && r==8 && norm==338 && p==56 && q==0 && c.x==26 && c.y==0);
    array<int,8> t{};
    for(int u=0;u<8;u++){ assert(c.target[u]%13==0); t[u]=c.target[u]/13; }
    assert(find(c.d.V.begin(),c.d.V.end(),t)!=c.d.V.end());
    int paired=0;
    for(auto a:c.roots){
      array<int,8> b{};
      for(int u=0;u<8;u++)b[u]=t[u]-a[u];
      assert(c.dot(a,t)==1 && c.dot(a,b)==-1 && a!=b);
      assert(find(c.roots.begin(),c.roots.end(),b)!=c.roots.end());
      paired+=(a<b);
    }
    assert(paired==28 && 2*2*(paired-c.x)==8 && 8<13);
   }else if(integral)c.dfs(c.n==64?~U(0):(U(1)<<c.n)-1,c.x,c.y,0);
   cout<<"stat "<<c.which<<' '<<r<<' '<<c.x<<' '<<c.y<<' '<<c.visited<<' '<<c.solutions<<'\n'<<flush;
  }
 }
}
