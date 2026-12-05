#include <bits/stdc++.h>
using namespace std;
using I=long long;
using V=array<int,16>;
int mod(I x,int p){int r=x%p;return r<0?r+p:r;}
int powm(int a,int k,int p){I b=1,x=a;while(k){if(k&1)b=b*x%p;k>>=1;x=x*x%p;}return b;}
bool possible(const vector<V>&vs,const V&rhs,int p){
 V B[16]={};
 for(V v:vs){
  for(int j=0;j<16;j++)v[j]=mod(v[j],p);
  for(int j=0;j<16;j++) if(v[j]){
   if(!B[j][j]){
    int t=powm(v[j],p-2,p);
    for(int l=j;l<16;l++)B[j][l]=mod(I(v[l])*t,p);
    break;
   }
   int t=v[j];for(int l=j;l<16;l++)v[l]=mod(v[l]-I(t)*B[j][l],p);
  }
 }
 V v=rhs;for(auto &c:v)c=mod(c,p);
 for(int j=0;j<16;j++)if(v[j]){
  if(!B[j][j])return false;
  int t=v[j];for(int l=j;l<16;l++)v[l]=mod(v[l]-I(t)*B[j][l],p);
 }
 return true;
}
I det3(I g[3][3]){
 return g[0][0]*(g[1][1]*g[2][2]-g[1][2]*g[2][1])-g[0][1]*(g[1][0]*g[2][2]-g[1][2]*g[2][0])+g[0][2]*(g[1][0]*g[2][1]-g[1][1]*g[2][0]);
}
bool pm(I scaled,int d,int f){
 if((scaled+18)%5)return false;
 for(int A=0;A<2;A++){
  I w=(scaled+18)/5+(d+f-57)*A;
  if(w<0||w>min(d,f)-A)continue;
  bool ok=true;
  for(auto [b,c]:vector<pair<int,int>>{{24,33},{5,33},{5,24}}){
   I X=220*(w-(d+f-b-c)*A)-b*c;
   auto diag=[&](int q){return 220LL*(q*q+q-(b+c)*q+b*c)-b*c;};
   if(X*X>diag(d)*diag(f)){ok=false;break;}
  }
  if(ok)return true;
 }
 return false;
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 const int ps[]={65521,2,3,5,7,11,13,17,19,23,29,31};
 for(int p:ps)for(int j=2;j*j<=p;++j)assert(p%j);
 string line;int i=0;map<int,int> hit;
 while(getline(cin,line)){
  istringstream in(line);
  int G[4][4],k,L,H;I D;
  for(auto &r:G)for(auto &x:r)in>>x;
  in>>D>>k>>L>>H;
  vector<V> cols;
  auto add=[&](int typ,array<int,4> v){
   V c{};c[typ]=1;
   for(int j=0;j<4;j++){assert((v[j]-2)%5==0);v[j]=(v[j]-2)/5;c[2+j]=v[j];}
   int a=6;for(int j=0;j<4;j++)for(int l=j;l<4;l++)c[a++]=v[j]*v[l];cols.push_back(c);
  };
  for(int j=0;j<L+H;j++){array<int,4> v;for(auto &x:v)in>>x;add(j>=L,v);}
  for(int j=0;j<4;j++){array<int,4> v;copy(G[j],G[j]+4,v.begin());add(j>=k,v);}
  I adj[4][4];
  for(int i0=0;i0<4;i0++)for(int j0=0;j0<4;j0++){
   I Q[3][3];for(int v=0,x=0;v<4;v++)if(v!=j0){
    for(int w=0,y=0;w<4;w++)if(w!=i0)Q[x][y++]=G[v][w];x++;
   }
   adj[i0][j0]=((i0+j0)%2?-1:1)*det3(Q);
  }
  auto good=[&](int t,int w){
   auto &a=cols[t];auto &b=cols[w];I z=0;
   for(int i0=0;i0<4;i0++)for(int j0=0;j0<4;j0++)z+=(5*a[2+i0]+2)*adj[i0][j0]*(5*b[2+j0]+2);
   return z%D==0&&pm(z/D,30+a[1],30+b[1]);
  };
  V rhs={164,56,-88,-88,-88,-88};
  int a=6;for(int j=0;j<4;j++)for(int l=j;l<4;l++){int q=2660*G[j][l]+880;assert(q%25==0);rhs[a++]=q/25;}
  int miss=0;int n=cols.size();
  for(int u=n-4;u<n;u++)for(int v=u+1;v<n;v++)if(!good(u,v))miss=-1;
  vector<V> keep;
  if(!miss){
   for(int u=0;u<n;u++){
    bool ok=true;for(int v=n-4;v<n;v++)if(v!=u&&!good(u,v)){ok=false;break;}
    if(ok)keep.push_back(cols[u]);
   }
   for(int p:ps)if(!possible(keep,rhs,p)){miss=p;break;}
  }
  ++hit[miss];if(!miss)cout<<i<<' '<<line<<'\n';i++;

 }
 for(auto [p,n]:hit)cerr<<p<<' '<<n<<'\n';
}
