#include <bits/stdc++.h>
using namespace std;using U=uint64_t;using V=array<int,8>;
int dot(V a,V b){int q=0;for(int i=0;i<8;i++)q+=a[i]*b[i];return q;}
int pop(U a){return __builtin_popcountll(a);}
int get(U a){return __builtin_ctzll(a);}
U bit(int i){return U(1)<<i;}
vector<V> roots, candidates;array<U,64> adj,conf;
long long nodes, accepted;
int center,required;
vector<array<int,64>> perms;
set<pair<U,int>> seeds;unordered_set<U> complete;
bool add(U &S,U &P,int i){
 U x=bit(i);
 if(!(P&x)||conf[i]&S)return false;
 S|=x;P&=~(x|conf[i]);
 return true;
}
int tri(U a){
 int z=0;
 for(U q=a;q;q&=q-1){int i=get(q);z+=pop((q&(q-1))&adj[i]);}
 return z;
}
void go(U S,U P){
 ++nodes;
 while(true){
  if(pop(S|P)<12)return;
  U oldS=S,oldP=P;
  for(U q=S;q;q&=q-1){
   int i=get(q);int a=pop(S&adj[i]),b=pop(P&adj[i]);
   int lo=max(i==required?11:7,a+!(a&1)),hi=min(17,(a+b)-!(a+b&1));
   if(lo>hi)return;
   int T=tri((S|P)&adj[i]);
   if(2*T+23*(18-lo)<223)return;
   if(a==hi)P&=~adj[i];
   for(U r=q&(q-1);r;r&=r-1){
    int j=get(r);U X=adj[i]&adj[j];int cap=(adj[i]&bit(j))?13:12;
    int c=pop(X&S);
    if(c>cap)return;
    if(c==cap)P&=~X;
   }
  }
  if(oldP!=P)continue;
  for(U q=S;q;q&=q-1){
   int i=get(q);int s=pop(S&adj[i]);int d=max(i==required?11:7,s+!(s&1));
   if(s+pop(P&adj[i])==d){U m=P&adj[i];for(;m;m&=m-1)if(!add(S,P,get(m)))return;}
  }
  if(oldS==S)break;
 }
 if(!P){
  if(!S)return;
  U X=bit(get(S)),Y=0;
  do{Y=X;for(U q=X;q;q&=q-1)X|=S&adj[get(q)];}while(X!=Y);
  if(X!=S)return;
  if(!complete.insert(S).second)return;
  ++accepted;cout<<center<<" "<<pop(S);for(U q=S;q;q&=q-1)for(int x:candidates[get(q)])cout<<" "<<x;cout<<"\n";
  return;
 }
 int b=-1,score=-1;
 for(U q=P;q;q&=q-1){
  int i=get(q),g=4*pop(conf[i]&P)+pop(S&adj[i]);
  if(g>score){score=g;b=i;}
 }
 go(S,P&~bit(b));
 if(add(S,P,b))go(S,P);
}
void seed(U S,U P,int mark){
 if(!seeds.insert({S,mark}).second)return;
 if(pop(S)>=5){required=mark;go(S,P);return;}
 U cand=(mark<0?P:(P&adj[mark])),seen=0;
 for(U q=cand;q;q&=q-1){
  int i=get(q);
  if(seen&bit(i))continue;
  U O=bit(i),W=0;
  do{
   W=O;
   for(const auto &p:perms){
    bool ok=true;for(U l=S;l;l&=l-1){int j=get(l);if(p[j]!=j){ok=false;break;}}
    if(!ok)continue;
    for(U l=W;l;l&=l-1)O|=bit(p[get(l)]);
   }
  }while(O!=W);
  assert(!(O&~cand));
  seen|=O;
  U X=S,Y=P;if(add(X,Y,i))seed(X,Y,mark<0?i:mark);
 }
}
int main(){
 for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)for(int a:{-2,2})for(int b:{-2,2}){V r{};r[i]=a;r[j]=b;roots.push_back(r);}
 for(int i=0;i<256;i++)if(!(__builtin_popcount(i)&1)){V r{};for(int j=0;j<8;j++)r[j]=1-2*((i>>j)&1);roots.push_back(r);}
 int n;if(!(cin>>n))return 1;
 for(center=0;center<n;center++){
  int s,m,k; V w{};cin>>s>>m>>k;for(int &a:w)cin>>a;
  candidates.clear();for(auto r:roots)if(dot(r,w)==4)candidates.push_back(r);
  assert((int)candidates.size()==m&&m<=64);
  U P=m==64?~U(0):bit(m)-1;
  for(int i=0;i<m;i++){
   adj[i]=conf[i]=0;
   for(int j=0;j<m;j++){
    int q=dot(candidates[i],candidates[j]);
    if(q==4)adj[i]|=bit(j);if(q<0)conf[i]|=bit(j);
   }
  }
  for(int i=0;i<m;i++)if(pop(adj[i])<7)P&=~bit(i);
  accepted=nodes=0;seeds.clear();complete.clear();perms.clear();
  map<V,int> lookup;for(int i=0;i<m;i++)lookup[candidates[i]]=i;
  for(auto r:roots)if(dot(r,w)==0){
   array<int,64> p{};
   for(int i=0;i<m;i++){
    V x=candidates[i];int s=dot(x,r);assert(s%4==0);
    for(int j=0;j<8;j++)x[j]-=(s/4)*r[j];
    p[i]=lookup.at(x);
   }
   perms.push_back(p);
  }
  seed(0,P,-1);
  cerr<<center<<" "<<s<<" "<<m<<" "<<pop(P)<<" "<<nodes<<" "<<accepted<<"\n";
 }
}
