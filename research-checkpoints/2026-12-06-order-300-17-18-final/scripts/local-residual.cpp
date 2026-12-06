#include <bits/stdc++.h>
using namespace std;using V=array<int,8>;using U=uint32_t;
int dot(V a,V b){int t=0;for(int i=0;i<8;i++)t+=a[i]*b[i];return t;}
int pop(U x){return __builtin_popcount(x);}
int get(U x){return __builtin_ctz(x);}
U bit(int x){return U(1)<<x;}
struct Low{V v;U bits;int n;};
vector<V> roots,neigh,lr;
vector<Low> opts;
U HA[27],S;
int chosen[7],coord[7],sig[7],E[7],T,k,hh;
int cap[27][27],used[27][27],maxR,minR;
long long visits;
bool search(int t,int start,int axes,int R,int edges){
 ++visits;
 if(R>maxR||R+edges>T||start==(int)opts.size())return false;
 if(R+(k-t)*opts[start].n<minR)return false;
 if(R+edges+(k-t)*opts[start].n+(k-t)*t+(k-t)*(k-t-1)/2<T)return false;
 if(t==k){
  if(R+edges!=T)return false;
  return true;
 }
 for(int p=start;p<(int)opts.size();p++){
  auto L=opts[p];if(R+L.n>maxR)continue;
  if(R+(k-t)*L.n<minR)break;
  bool ok=true;
  vector<pair<int,int>> hit;
  for(U x=L.bits;x;x&=x-1){
   int i=get(x);
   for(U z=x&(x-1);z;z&=z-1){
    int j=get(z);if(used[i][j]>=cap[i][j])ok=false;
    hit.push_back({i,j});
   }
  }
  if(!ok)continue;
  for(auto [i,j]:hit)used[i][j]++;
  chosen[t]=p;
  for(int z=0;z<=axes;z++)for(int s:{1,-1}){
   if(z==axes && s<0)continue;
   coord[t]=z;sig[t]=s;int ed=0;ok=true;
   for(int j=0;j<t;j++){
    int d=dot(L.v,opts[chosen[j]].v)/4+(coord[j]==z?sig[j]*s:0);
    if(d<0||d>1){ok=false;break;} if(d)ed|=1<<j;
   }
   if(!ok||edges+pop(ed)+R+L.n>T)continue;
   E[t]=ed;
   for(int j=0;j<t;j++)if(ed&bit(j))E[j]|=bit(t);
   for(int i=0;i<=t && ok;i++){
    const auto A=opts[chosen[i]];
    if(A.n+pop(E[i])>11){ok=false;break;}
    for(int j=i+1;j<=t;j++){
     const auto B=opts[chosen[j]];
     const int c=1+pop(A.bits&B.bits)+pop(E[i]&E[j]);
     if(c>((E[i]&bit(j))?10:11)){ok=false;break;}
    }
    if(!ok)break;
    for(U v=S;v;v&=v-1){
     int a=get(v), count=1+pop(A.bits&HA[a]);
     for(U b=E[i];b;b&=b-1)count+=(opts[chosen[get(b)]].bits&bit(a))!=0;
     if(count>11){ok=false;break;}
    }
   }
   if(ok&&search(t+1,p,axes+(z==axes),R+L.n,edges+pop(ed)))return true;
   for(int j=0;j<t;j++)E[j]&=~bit(t);
  }
  for(auto [i,j]:hit)used[i][j]--;
 }
 return false;
}
int main(){
 for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)for(int a:{-2,2})for(int b:{-2,2}){V r{};r[i]=a;r[j]=b;roots.push_back(r);}
 for(int i=0;i<256;i++)if(!(__builtin_popcount(i)&1)){V r{};for(int j=0;j<8;j++)r[j]=1-2*((i>>j)&1);roots.push_back(r);}
 V w={0,0,0,0,0,0,2,2};
 vector<V> marks={{2,0,0,0,0,0,2,0},{1,1,1,1,1,1,1,1}};
 int type,h,e,i0=0;uint64_t ignore;
 while(cin>>type>>h>>S>>e>>ignore){
  int row=i0++;
  V mark=marks.at(type);neigh.clear();lr.clear();opts.clear();
  for(auto r:roots)if(dot(r,mark)==4){lr.push_back(r);if(dot(r,w)==4)neigh.push_back(r);}
  assert(pop(S)==h&&h==11&&(int)neigh.size()==27);
  for(int i=0;i<27;i++){HA[i]=0;for(int j=0;j<27;j++)if(dot(neigh[i],neigh[j])==4)HA[i]|=bit(j);}
  for(int i=0;i<27;i++)for(int j=i+1;j<27;j++)cap[i][j]=((HA[i]&bit(j))?13:12)-1-pop(S&HA[i]&HA[j]);
  for(auto r:lr){
   U b=0;bool good=true;
   for(U q=S;q;q&=q-1){
    int i=get(q),z=dot(r,neigh[i]);
    if(z==4)b|=bit(i);else if(z!=0){good=false;break;}
   }
   if(good&&pop(b)<=11)opts.push_back({r,b,pop(b)});
  }
  stable_sort(opts.begin(),opts.end(),[](auto a,auto b){return a.n>b.n;});
  k=18-h; T=(223-k)/2-e;minR=max(0,2*T-11*k);maxR=min(11*k,T);
  visits=0; memset(E,0,sizeof(E));memset(used,0,sizeof(used));
  bool yes=search(0,0,0,0,0);
  cout<<row<<" "<<type<<" "<<h<<" "<<S<<" "<<e<<" "<<visits<<" "<<(yes?"OPEN":"closed")<<"\n";
  if(yes){
   for(int j=0;j<k;j++){auto L=opts[chosen[j]];cout<<"w "<<row;for(auto a:L.v)cout<<" "<<a;cout<<" "<<coord[j]<<" "<<sig[j]<<" "<<E[j]<<"\n";}
  }
 }
}
