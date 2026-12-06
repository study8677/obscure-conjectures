#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using R=array<int,8>; vector<R> roots, ort;
int dot(R a,R b){int v=0;for(int i=0;i<8;i++)v+=a[i]*b[i];return v;}
R x={0,0,0,0,0,0,2,-2}; array<int,16> picked;int adj[50][50];map<pair<int,int>,int> highCases;
int countSets=0; int comps=0;
void hext(const vector<R>&g,vector<R>& w, const vector<R>& poss, int j){
 if(w.size()>11)return;
 if(j<(int)poss.size()){
  hext(g,w,poss,j+1);
  for(auto a:w)if(dot(a,poss[j])<0)return;
  w.push_back(poss[j]);hext(g,w,poss,j+1);w.pop_back();return;
 }
 vector<R> vs=g;vs.insert(vs.end(),w.begin(),w.end());
 int V=vs.size(),degs[32]={},T[32]={};
 for(int i=0;i<V;i++)for(int j=i+1;j<V;j++){
  adj[i][j]=adj[j][i]=(dot(vs[i],vs[j])==4);
  degs[i]+=adj[i][j];degs[j]+=adj[i][j];
 }
 for(int i=0;i<V;i++)if(degs[i]<12||degs[i]>16||degs[i]%2)return;
 for(int i=0;i<V;i++)for(int j=i+1;j<V;j++)if(adj[i][j])for(int k=j+1;k<V;k++)if(adj[i][k]&&adj[j][k])T[i]++,T[j]++,T[k]++;
 for(int i=0;i<V;i++){int k=22-degs[i];if(T[i]+k*10<137-k/2)return;}
 assert(T[0]==80); int c=-1;
 for(int i=0;i<6;i++){bool t=true;for(int j=2;j<17;j++)if(g[j][i]!=g[1][i])t=false;if(t){assert(c==-1);c=i;}}
 assert(c>=0); array<int,6> dirs{};
 for(auto a:w){assert(a[c]==2*g[1][c]);for(int i=0;i<6;i++)if(i!=c&&a[i]){assert(abs(a[i])==2);dirs[i]++;}}
 int singles=count(dirs.begin(),dirs.end(),1),pairs=count(dirs.begin(),dirs.end(),2);
 for(int q:dirs)assert(q<=2);
 assert((V==22&&singles==5&&pairs==0)||(V==23&&singles==0&&pairs==3)||(V==27&&singles==0&&pairs==5));
 highCases[{V,T[0]}]++;comps++;
}
void visit(int i,int e){
 if(i==16){
  if(e<74)return;
  vector<R> g{ x },poss,w;
  for(int t:picked)g.push_back(roots[t]);
  for(auto a:ort){bool valid=true;for(auto b:g)if(dot(a,b)<0)valid=false;if(valid)poss.push_back(a);}
  countSets++;
  hext(g,w,poss,0);
  return;
 }
 for(int j:{i,i+16}){
  int s=0;for(int k=0;k<i;k++)s+=dot(roots[j],roots[picked[k]])==4;
  picked[i]=j;visit(i+1,e+s);
 }
}
int main(){
 for(int pass=0;pass<2;pass++)for(int b=0;b<32;b++)if(__builtin_popcount(b)%2){
  int q=pass?(63^b):b;R r{};for(int i=0;i<6;i++)r[i]=1-2*(q>>i&1);r[6]=1;r[7]=-1;roots.push_back(r);
 }
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int a:{-2,2})for(int b:{-2,2}){R r{};r[i]=a;r[j]=b;ort.push_back(r);}
 visit(0,0);cout<<countSets<<" "<<comps<<"\n";
 for(auto [x,n]:highCases)cout<<x.first<<" "<<x.second<<" "<<n<<"\n";
}
