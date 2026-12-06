#include <iostream>
#include <vector>
#include <algorithm>
#include <set>
#include <tuple>
using namespace std;
int V,hubP,R,aux,axes;int w[12],d[12],p[12],remn[12],ad[12];
long long ct[4][13]={},assigns=0;
bool ok(int i,int j){return w[i]+w[j]>=8 && w[i]+w[j]<=12;}

void out(){
 int reach=1,old=0;while(reach!=old){old=reach;for(int i=0;i<V;i++)if(reach>>i&1)reach|=ad[i];}if(reach!=(1<<V)-1)return;
 int color[12];fill(color,color+V,-1);color[0]=0;
 for(int pass=0;pass<V;pass++) for(int i=0;i<V;i++) if(color[i]>=0) for(int j=i+1;j<V;j++) if(ad[i]>>j&1){
  if(color[j]==color[i])return;
  if(color[j]<0)color[j]=1-color[i];
 }
 for(int pass=0;pass<V;pass++)for(int i=0;i<V;i++)if(color[i]>=0)for(int j=0;j<V;j++)if(ad[i]>>j&1){
  if(color[j]==color[i])return;
  if(color[j]<0)color[j]=1-color[i];
 }
 for(int i=0;i<V;i++)if(p[i]&&color[i]!=0)return;
 int E=0,pa=0;for(int i=0;i<V;i++){E+=__builtin_popcount((unsigned)ad[i]);pa+=p[i];}
 if(axes==12 && ((E/2+pa)%2==0))return;
 ++ct[hubP][axes];
 cout<<hubP<<" "<<axes<<" "<<V;
 for(int i=0;i<V;i++)cout<<" "<<p[i];
 for(int i=0;i<V;i++)cout<<" "<<ad[i];
 cout<<"\n";
}
void go(int i){
 if(i==V){out();return;}
 int k=remn[i];if(k<0)return;
 vector<int> cand;for(int j=i+1;j<V;j++)if(remn[j] && ok(i,j))cand.push_back(j);
 if(k>(int)cand.size())return;
 vector<int> lab(cand.size());
 for(int a=0;a<(int)cand.size();a++){
   int u=cand[a];lab[a]=a;
   for(int b=0;b<a;b++){int v=cand[b];if(w[u]==w[v]&&p[u]==p[v]&&ad[u]==ad[v]){lab[a]=lab[b];break;}}
 }
 for(unsigned s=0;s<(1u<<cand.size());s++){
  if(__builtin_popcount(s)!=k)continue;
  // Equivalent vertices have identical type and adjacency to the processed prefix.
  // Choose a prefix among each equivalence group (other choices are relabelings).
  bool bad=false;for(int a=0;a<(int)cand.size()&&!bad;a++)if(s>>a&1)
    for(int b=0;b<a;b++)if(lab[a]==lab[b]&&!(s>>b&1)){bad=true;break;}
  if(bad)continue;
  for(int a=0;a<(int)cand.size();a++)if(s>>a&1){int j=cand[a];--remn[j];ad[j]|=1<<i;ad[i]|=1<<j;}
  bool possible=true;
  for(int j=i+1;j<V&&possible;j++){
    int cap=0;for(int k2=i+1;k2<V;k2++)if(k2!=j&&remn[k2]&&ok(j,k2))cap++;
    if(remn[j]>cap)possible=false;
  }
  if(possible)go(i+1);
  for(int a=0;a<(int)cand.size();a++)if(s>>a&1){int j=cand[a];++remn[j];ad[j]^=1<<i;ad[i]^=1<<j;}
 }
}
vector<pair<int,int>> typ={{2,0},{4,0},{6,0},{8,0},{8,1},{8,2},{8,3},{10,0}};
void aux_assign(int i,int minT,int attach){
 if(i==V){axes=V+attach;if(axes>12)return;++assigns;
   for(int j=0;j<V;j++){remn[j]=w[j]-2*p[j];ad[j]=0;}
   for(int j=1;j<=R;j++){ad[0]|=1<<j;ad[j]|=1;remn[j]--;}
   go(1);return;
 }
 for(int t=minT;t<(int)typ.size();t++){
  auto [D,H]=typ[t];
  if(V+attach+H<=12&&D-2*H<V){w[i]=D;p[i]=H;aux_assign(i+1,t,attach+H);}
 }
}
int main(){
 for(hubP=1;hubP<=3;hubP++){R=8-2*hubP;w[0]=8;p[0]=hubP;
  for(aux=0;aux<=3+hubP;aux++) {V=1+R+aux;
   for(int x=0;x<=R;x++){for(int i=1;i<=R;i++){w[i]=(i<=x?2:4);p[i]=0;}
    aux_assign(R+1,0,hubP);
   }
  }
 }
 cerr<<"assignments "<<assigns<<"\n";
 for(int i=1;i<=3;i++)for(int a=0;a<=12;a++)if(ct[i][a])cerr<<i<<" "<<a<<" "<<ct[i][a]<<"\n";
}
