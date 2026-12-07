#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <map>
#include <limits>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using V=array<int,5>;
using G=array<array<long long,4>,4>;
struct YY{V d; int mask;G g;};
vector<YY> yy;
const vector<pair<int,int>> coords=[](){vector<pair<int,int>> a;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)a.push_back({i,j});return a;}();
bool psd_rank(G A,int lim){
 long long p=1;int r=0;
 for(int i=0;i<4;i++){
  auto a=A[i][i];if(a<0)return false;
  if(!a){for(int j=i+1;j<4;j++)if(A[j][i])return false;continue;}
  if(++r>lim)return false;
  for(int j=i+1;j<4;j++)for(int k=i+1;k<=j;k++){
   __int128 z=(__int128)a*A[j][k]-(__int128)A[j][i]*A[k][i];
   assert(z%p==0 && z/p>=numeric_limits<long long>::min() && z/p<=numeric_limits<long long>::max());A[j][k]=(long long)(z/p);
  }
  p=a;
 }return true;
}
struct Opt{V q,xy;int single,norm;};
struct Part{int c;V missing;vector<Opt> options;int maxnorm;};
struct Search {
 int s,N,J,k;
 vector<int> short_masks,cs,labels;
 V initial{},colors{};
 vector<Part> parts;
 vector<int> tail;
 vector<V> qs;
 long long profiles=0,states=0,trace_pass=0,rank_tests=0,feasible=0;
 map<pair<int,V>,vector<Opt>> cached;
 Search(int a,int b,vector<int> hm):s(a),N(b),J(47+2*N-14*(s-5)),short_masks(hm){
  for(int y=0;y<5;y++){initial[y]=31-s;for(size_t i=0;i<hm.size();i++)if(hm[i]>>y&1){initial[y]++;colors[y]|=1<<i;}}
 }
 vector<Opt> options(int c,V miss){
  auto id=make_pair(c,miss);
  if(cached.count(id))return cached[id];
  vector<Opt> out;V q{},xy{};
  auto add=[&](auto&& add,int y,int total,int norm)->void{
   if(y==5){int z=c*(15-c-total);if(z>=0&&z<=J)out.push_back({q,xy,z,norm});return;}
   int e=c-miss[y];
   for(int r=(e>0);r<=(initial[y]+e)/c;r++){
    q[y]=r;xy[y]=c*r-e;add(add,y+1,total+r,norm+(r-1)*(r-1));
   }
  };
  add(add,0,0,0);cached[id]=out;return out;
 }
 bool rec(int i,V room,int j,int norm){
  states++;
  if(norm+tail[i]<14*(k-2))return false;
  if(i>=2){
   for(auto [y,z]:coords){
    int sum=0,sq=0;for(auto q:qs){int d=q[y]-q[z];sum+=d;sq+=d*d;}
    int var=i*sq-sum*sum;if(var>36*i)return false;
    if(i==k&&k==6&&var!=34*i&&var!=36*i)return false;
   }
  }
  if(i==k){
   int tsum=0,tsq=0,sqrow=0,sqcol=0,u=0;
   V col{};
   for(auto q:qs){int S=0;for(int y=0;y<5;y++){col[y]+=q[y];S+=q[y];tsq+=q[y]*q[y];}tsum+=S;sqrow+=S*S;}
   for(int y=0;y<5;y++){sqcol+=col[y]*col[y];u+=room[y];}
   if(5*k*tsq-k*sqrow-5*sqcol+tsum*tsum<5*k*14*(k-2))return false;
   trace_pass++;
   G T{};
   for(int y=0;y<4;y++)for(int z=0;z<=y;z++){
    int val=0;for(auto q:qs)val+=(q[y]-q[4])*(q[z]-q[4]);
    T[y][z]=k*val-(col[y]-col[4])*(col[z]-col[4]);
   }
   for(const auto &z:yy){
    bool ok=true;int rem=0;
    for(int y=0;y<5;y++){if(z.d[y]>room[y])ok=false;rem+=room[y]-z.d[y];}
    if(!ok||rem>j)continue;
    G A{};for(int y=0;y<4;y++)for(int t=0;t<=y;t++)A[y][t]=k*z.g[y][t]-T[y][t];
    rank_tests++;
    if(psd_rank(A,6-k))return true;
   }
   return false;
  }
  array<array<bool,5>,5> ord{};
  for(auto [a,b]:coords){
   bool eq=colors[a]==colors[b];
   for(auto q:qs)eq=eq&&q[a]==q[b];
   ord[a][b]=eq;
  }
  for(const auto &z:parts[i].options){
   if(z.single>j)continue;
   V nr=room;bool ok=true;
   for(int y=0;y<5;y++)if((nr[y]-=z.xy[y])<0)ok=false;
   if(!ok)continue;
   for(auto [a,b]:coords)if(ord[a][b]&&z.q[a]>z.q[b])ok=false;
   if(!ok)continue;
   qs.push_back(z.q);
   if(rec(i+1,nr,j-z.single,norm+z.norm))return true;
   qs.pop_back();
  }return false;
 }
 bool allocate(int r){
  if(r<(int)short_masks.size()){
   bool f=false;
   for(int i=0;i<k;i++){labels.push_back(i);if(allocate(r+1))f=true;labels.pop_back();}
   return f;
  }
  vector<vector<int>> cls(k);
  for(int i=0;i<r;i++)cls[labels[i]].push_back(i);
  for(int i=0;i<k;i++){
   if((int)cls[i].size()>cs[i])return false;
   if(i+1<k&&cs[i]==cs[i+1]&&cls[i]<cls[i+1])return false;
  }
  parts.clear();profiles++;
  for(int i=0;i<k;i++){
   V M{};for(auto j:cls[i])for(int y=0;y<5;y++)M[y]+=(short_masks[j]>>y)&1;
   auto C=options(cs[i],M);int ma=-1000000;for(auto z:C)ma=max(ma,z.norm);
   parts.push_back({cs[i],M,C,ma});
  }
  stable_sort(parts.begin(),parts.end(),[](const Part&a,const Part&b){return a.options.size()<b.options.size();});
  tail.assign(k+1,0);for(int i=k-1;i>=0;i--)tail[i]=tail[i+1]+parts[i].maxnorm;
  qs.clear();
  return rec(0,initial,J,0);
 }
 void part(int left,int lo,int room,int cost){
  if(!left){
   if(cost>J+5*(31-s))return;
   k=cs.size();if(allocate(0)){feasible++;cout<<"Surviving partition";for(auto c:cs)cout<<" "<<c;cout<<"\n";}
   return;
  }
  if(!room||cost>J+5*(31-s))return;
  for(int c=lo;c<=10&&c<=left;c++){cs.push_back(c);part(left-c,c,room-1,cost+c*(10-c));cs.pop_back();}
 }
 void run(){
  part(s,1,6,0);
  cout<<s<<" "<<N<<" shapes "<<profiles<<" states "<<states<<" trace "<<trace_pass<<" rank "<<rank_tests<<" feasible "<<feasible<<endl;
 }
};
int main(int argc,char **argv){
 for(int m=0;m<1024;m++){
  V d{};array<V,5>A{};
  for(int i=0;i<10;i++)if(m>>i&1){
    auto [u,v]=coords[i];d[u]++;d[v]++;A[u][v]=A[v][u]=1;
  }
  G B{};for(int i=0;i<4;i++)for(int j=0;j<=i;j++)B[i][j]=18*(1+(i==j))+A[i][j]-A[i][4]-A[4][j];
  yy.push_back({d,m,B});
 }
 int f=argc>1?atoi(argv[1]):0;
 if(!f||f==119)Search(25,119,{3,6,5}).run();
 if(!f||f==121)Search(25,121,{3,3}).run();
 if(!f||f==125)Search(25,125,{}).run();
}
