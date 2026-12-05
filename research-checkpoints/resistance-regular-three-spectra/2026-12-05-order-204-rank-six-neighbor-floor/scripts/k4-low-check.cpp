#include <bits/stdc++.h>
using namespace std;using U=unsigned;
int n,k; U adj[32],bad[32],allow[300],one[300];
int B[300][300],t[4],dd[4][4],xc[4]; U masks[4];
uint64_t cap=0,goods=0,local=0,maxopts=0;
int pop(U u){return __builtin_popcount(u);}
bool pairwise(U s,int edge,int e){
  int a[4][4]{},deg[4]{},m[4][4]{},q=0,es=0;
  for(int i=0;i<4;i++)for(int j=i+1;j<4;j++,q++){
    int w=(edge>>q)&1;a[i][j]=a[j][i]=w;deg[i]+=w;deg[j]+=w;es+=w;
    m[i][j]=m[j][i]=w-B[t[i]][t[j]];
    if(abs(m[i][j])>1)return false;
  }
  if(es!=e)return false;
  for(int i=0;i<4;i++){
    m[i][i]=1;
    if(deg[i]+xc[i]>12)return false;
    for(int j=i+1;j<4;j++){
      int C=1+pop(masks[i]&masks[j]);for(int u=0;u<4;u++)C+=a[i][u]*a[j][u];
      if(C>9+a[i][j])return false;
    }
  }
  for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if(m[i][j])
    for(int r=0;r<4;r++)if(m[i][r]!=m[i][j]*m[j][r])return false;
  return true;
}
bool choices(U s,int E,const vector<int>& o,int from,int pos,int total){
 if(total+6+(4-pos)*12+E<148||total+E>148)return false;
 if(pos==4){
   int residual=148-E-total;
   if(residual<0||residual>6)return false;
   for(U u=s;u;u&=u-1){
     U b=u&-u;int j=__builtin_ctz(b),x=pop(adj[j]&s);
     for(int i=0;i<4;i++)x+=(masks[i]&b)!=0;
     if(x>15)return false;
   }
   for(U u=s;u;u&=u-1)for(U v=u&(u-1);v;v&=v-1){
     int i=__builtin_ctz(u),j=__builtin_ctz(v);U b=(1u<<i)|(1u<<j);
     int x=pop(adj[i]&adj[j]&s)+1;
     for(int z=0;z<4;z++)x+=(masks[z]&b)==b;
     if(x>((adj[i]>>j&1)?15:12))return false;
   }
   for(int e=0;e<64;e++)if(pop(e)==residual&&pairwise(s,e,residual))return true;
   return false;
 }
 for(int h=from;h<(int)o.size();h++){
   int j=o[h];t[pos]=j;masks[pos]=one[j]&s;xc[pos]=pop(masks[pos]);
   if(choices(s,E,o,h,pos+1,total+xc[pos]))return true;
 }
 return false;
}
void check(U s,int e){
 if(e<100||e>148)return;
 int slack=0;U d15=0;
 for(U u=s;u;u&=u-1){
   int i=__builtin_ctz(u),k=pop(adj[i]&s);
   if(k>15)return;
   if(k==15)d15|=1u<<i;
   slack+=max(0,11-k);
 }
 if(slack>22)return;
 for(U u=s;u;u&=u-1)for(U v=u&(u-1);v;v&=v-1){
   int i=__builtin_ctz(u),j=__builtin_ctz(v);
   if(pop(adj[i]&adj[j]&s)+1>((adj[i]>>j&1)?15:12))return;
 }
 ++local;
 vector<int> o;for(int j=0;j<k;j++)if(!(s&~allow[j])&&!(one[j]&d15)&&pop(s&one[j])<=12)o.push_back(j);
 maxopts=max(maxopts,(uint64_t)o.size());
 if(choices(s,e,o,0,0,0))++goods;
}
void step(U u,U s,int m,int e){
 if(!m){check(s,e);return;}
 if(pop(u)<m||e>148||e+m*15<100)return;
 int i=__builtin_ctz(u);U bit=1u<<i,v=u^bit;
 int t=pop(adj[i]&s);if(t<=15)step(v&~bad[i],s|bit,m-1,e+t);
 step(v,s,m,e);
}
int main(){cin>>n>>k;for(int i=0;i<n;i++)cin>>adj[i];for(int i=0;i<n;i++)cin>>bad[i];for(int i=0;i<k;i++)cin>>allow[i]>>one[i];for(int i=0;i<k;i++)for(int j=0;j<k;j++)cin>>B[i][j];
step((1u<<n)-1,0,18,0);cout<<local<<' '<<maxopts<<' '<<goods<<endl;}
