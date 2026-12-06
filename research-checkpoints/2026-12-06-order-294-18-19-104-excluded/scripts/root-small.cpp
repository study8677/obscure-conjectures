#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
using R=array<int,8>;using U=uint32_t;
vector<R> roots,ort; vector<int> signs; int ind[64],actions[6][32];
R mark={0,0,0,0,0,0,2,-2};
int dot(const R&a,const R&b){int v=0;for(int i=0;i<8;i++)v+=a[i]*b[i];return v;}
U move(U a,int g){U b=0;while(a){int j=__builtin_ctz(a);a&=a-1;b|=U(1)<<actions[g][j];}return b;}
unordered_set<U> done;
map<pair<int,int>,int64_t> hist;int cases;
int m,mmax;
void extend(vector<R>&vs,const vector<R>&r,int pos){
 int n=vs.size();
 if(n>28)return;
 for(const auto &a:vs){
  int k=0,z=0;for(const auto &b:vs) k+=dot(a,b)==4;
  if(k>mmax)return;
  for(int j=pos;j<(int)r.size();j++)z+=dot(a,r[j])==4;
  if(k+z<7)return;
 }
 if(pos==(int)r.size()){
  int ds[28]={},ts[28]={};
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(dot(vs[i],vs[j])==4){
   ds[i]++;ds[j]++;
   for(int k=j+1;k<n;k++)if(dot(vs[i],vs[k])==4&&dot(vs[j],vs[k])==4)ts[i]++,ts[j]++,ts[k]++;
  }
  for(int i=0;i<n;i++)if(ds[i]%2==0||ds[i]<7||ds[i]>mmax||ts[i]+9*(19-ds[i])<102-(19-ds[i])/2)return;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
   int w=0;
   for(int l=0;l<n;l++)w+=(dot(vs[i],vs[l])==4&&dot(vs[j],vs[l])==4);
   if(w>(dot(vs[i],vs[j])==4?12:9))return;
  }
  int p[28];for(int i=0;i<n;i++)p[i]=i;
  for(int i=0;i<n;i++)for(int j=0;j<i;j++)if((ds[i]==7||ds[j]==7)&&dot(vs[i],vs[j])==4){
   int a=p[i],b=p[j];for(int k=0;k<n;k++)if(p[k]==b)p[k]=a;
  }
  for(int i=0;i<n;i++) if(ds[i]==7){
   int N=0;for(int j=0;j<n;j++)N+=p[i]==p[j];if(N>15)return;
  }
  for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(p[i]==p[j]){
   int w=0;for(int l=0;l<n;l++)w+=(dot(vs[i],vs[l])==4&&dot(vs[j],vs[l])==4);
   int bound=(dot(vs[i],vs[j])==4?12:9)-w;
   if(bound<0||bound>19-max(ds[i],ds[j]))return;
  }
  hist[{m,n}]++;
  cout<<"COMP "<<m<<" "<<n;for(auto r:vs)for(int z:r)cout<<" "<<z;cout<<"\n";
  return;
 }
 extend(vs,r,pos+1);
 for(const auto &v:vs)if(dot(v,r[pos])<0)return;
 vs.push_back(r[pos]);extend(vs,r,pos+1);vs.pop_back();
}
void record(U a,int e){
 if(e<102-(19-m)/2-9*(19-m)||done.count(a))return;
 vector<U> work={a};done.insert(a);
 for(size_t i=0;i<work.size();i++)for(int g=0;g<6;g++){
  U b=move(work[i],g);if(done.insert(b).second)work.push_back(b);
 }
 vector<R> vs={mark},possible;
 while(a){int j=__builtin_ctz(a);a&=a-1;vs.push_back(roots[j]);}
 for(auto x:ort){bool ok=true;for(auto y:vs)if(dot(x,y)<0)ok=false;if(ok)possible.push_back(x);}
 ++cases;extend(vs,possible,0);
}
array<int,16> bases{};int picked[16];
void visit(int i,int k,U a,int e){
 if(k==m){record(a,e);return;}
 if(16-i<m-k)return;
 visit(i+1,k,a,e);
 for(int j:{bases[i],ind[63^signs[bases[i]]]}){
  int z=e;for(int t=0;t<k;t++)z+=dot(roots[j],roots[picked[t]])==4;
  picked[k]=j;visit(i+1,k+1,a|(U(1)<<j),z);
 }
}
int main(){
 int ia=0;for(int b=0;b<64;b++)if(__builtin_popcount(b)%2){
  ind[b]=roots.size();signs.push_back(b);
  R r{};for(int i=0;i<6;i++)r[i]=1-2*(b>>i&1);r[6]=1;r[7]=-1;roots.push_back(r);
  if(b<32)bases[ia++]=ind[b];
 }
 for(int j=0;j<32;j++){
  int b=signs[j];actions[5][j]=ind[b^3];
  for(int g=0;g<5;g++){int change=((b>>g)^(b>>(g+1)))&1;actions[g][j]=ind[b^(change*((1<<g)|(1<<(g+1))))];}
 }
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int a:{-2,2})for(int b:{-2,2}){R r{};r[i]=a;r[j]=b;ort.push_back(r);}
 for(int k:{9,7}){
  m=mmax=k;done.clear();cases=0;visit(0,0,0,0);
  cout<<k<<" stars "<<cases<<" masks "<<done.size()<<endl;
 }
 for(auto [p,n]:hist)cout<<p.first<<" "<<p.second<<" "<<n<<"\n";
}
