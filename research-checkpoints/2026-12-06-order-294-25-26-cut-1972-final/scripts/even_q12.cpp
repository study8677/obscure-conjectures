#include <iostream>
#include <vector>
#include <cstring>
using namespace std;
using U=unsigned;
int NA,NB,degc[12],cm[12][12];U adj[12];
vector<U> V,stars;
int n,E; long long count_rows=0;
int pc(U a){return __builtin_popcount(a);}
void out(){
 U R=1,Q=1;
 while(Q){int i=__builtin_ctz(Q);Q&=Q-1;U add=adj[i]&~R;Q|=add;R|=add;}
 if(pc(R)!=n)return;
 cout<<"["<<NA<<","<<NB<<","<<E<<",[";
 bool first=true;
 for(int i=0;i<NA;i++)for(int j=i+1;j<NA;j++)if((adj[i]>>j)&1){
  if(!first)cout<<",";first=false;cout<<"["<<i<<","<<j<<"]";
 }
 cout<<"],[";
 for(int i=0;i<NB;i++){if(i)cout<<",";cout<<stars[i];}
 cout<<"]]\n";count_rows++;
}
void dfs(int i,int d){
 if(i==d){out();return;}
 int needed=degc[i];
 U can=0;for(int j=i+1;j<d;j++)if(degc[j])can|=1u<<j;
 if(pc(can)<needed)return;
 for(U x=can;;x=(x-1)&can){
  if(pc(x)==needed) {
   adj[i]|=x;
   for(U a=x;a;a&=a-1){int j=__builtin_ctz(a);degc[j]--;adj[j]|=1u<<i;}
   bool ok=true;
   for(int j=0;j<i&&ok;j++)if((adj[i]>>j)&1){
    int t=pc((adj[i]&adj[j])&((1u<<NA)-1))+cm[i][j];
    if(t<2||t>3)ok=false;
   }
   if(ok)dfs(i+1,d);
   for(U a=x;a;a&=a-1){int j=__builtin_ctz(a);degc[j]++;adj[j]^=1u<<i;}
   adj[i]^=x;
  }
  if(!x)break;
 }
}
void build_degree_case(int d){
 memset(adj,0,sizeof(adj));memset(cm,0,sizeof(cm));
 for(int j=0;j<NB;j++)for(int i=0;i<NA;i++)if((stars[j]>>i)&1){
  adj[i]|=1u<<(NA+j);adj[NA+j]|=1u<<i;
 }
 int sum=0;
 for(int i=0;i<NA;i++){
  int c=pc(adj[i]);
  if(i>=d && c!=2)return;
  if(i<d){degc[i]=4-c;if(degc[i]<0||degc[i]>=d)return;sum+=degc[i];}
  for(int j=0;j<i;j++)cm[i][j]=cm[j][i]=pc(adj[i]&adj[j]);
 }
 if(sum==0||sum%2||sum/2>12)return;
 E=sum/2;dfs(0,d);
}
void choose(int from){
 if((int)stars.size()==NB){
  for(int d=2;d<=NA;d++)build_degree_case(d);
  return;
 }
 for(int i=from;i<(int)V.size();i++){
  stars.push_back(V[i]);choose(i);stars.pop_back();
 }
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 for(NA=8;NA<=11;NA++){
  V.clear();for(U m=0;m<(1u<<NA);m++)if(pc(m)==8)V.push_back(m);
  for(NB=1;NB+NA<=12;NB++){n=NA+NB;choose(0);}
 }
 NB=0;for(NA=5;NA<=6;NA++){n=NA;build_degree_case(NA);}
 cerr<<count_rows<<"\n";
}
