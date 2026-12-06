#include <bits/stdc++.h>
using namespace std; using U=uint32_t;using V=array<int,8>;
int dot(V a,V b){int q=0;for(int i=0;i<8;i++)q+=a[i]*b[i];return q;}
int pop(U a){return __builtin_popcount(a);}
int get(U a){return __builtin_ctz(a);}
U bit(int i){return U(1)<<i;}
vector<V> roots, neighbors, lows;
array<U,32> adj, neg;
vector<pair<U,U>> L;
vector<uint64_t> hits;
array<uint64_t,32> allowed;
int h,k,caseid;long long ct[5];unordered_set<U> seen;vector<array<int,32>> perms;
void visit(U S,int idx,int r,int e,uint64_t lp){
 if(r>h||r+((int)neighbors.size()-idx)<h)return;
 if(e+r*(h-r)+(h-r)*(h-r-1)/2 < (223-23*k+1)/2)return;
 if(r==h){
  ++ct[0];
  int def=k;for(U q=S;q;q&=q-1)def+=max(0,13-k-pop(S&adj[get(q)]));
  if(def>11){++ct[1];return;}
  int val[12]={};int a=0;
  for(uint64_t q=lp;q;q&=q-1){int j=__builtin_ctzll(q);int t=pop(S&L[j].first);if(t<=11)val[t]+=(t>=11?1:2);}
  int cap=0,ct0=0;
  for(int t=11;t>=0;t--){int n=min(val[t],k-ct0);ct0+=n;cap+=n*t;}
  if(ct0<k||cap<223-12*k-2*e){++ct[2];return;}
  if(seen.count(S))return;
  vector<U> todo={S};seen.insert(S);
  for(size_t z=0;z<todo.size();z++){
   U v=todo[z];
   for(auto &a:perms){
    U w=0;for(U q=v;q;q&=q-1)w|=bit(a[get(q)]);
    if(seen.insert(w).second)todo.push_back(w);
   }
  }
  ++ct[3];
  cout<<caseid<<" "<<h<<" "<<S<<" "<<e<<" "<<uint64_t(lp)<<"\n";
  return;
 }
 if(idx==(int)neighbors.size())return;
 visit(S,idx+1,r,e,lp);
 if(!(S&neg[idx]))visit(S|bit(idx),idx+1,r+1,e+pop(S&adj[idx]),lp&allowed[idx]);
}
int main(){
 for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)for(int a:{-2,2})for(int b:{-2,2}){V r{};r[i]=a;r[j]=b;roots.push_back(r);}
 for(int i=0;i<256;i++)if(!(__builtin_popcount(i)&1)){V r{};for(int j=0;j<8;j++)r[j]=1-2*((i>>j)&1);roots.push_back(r);}
 V w={0,0,0,0,0,0,2,2};
 // The 56 roots pairing to one with w split under signed permutations into
 // integer roots and half-integer roots. Audit both explicit representatives.
 vector<V> marks={{2,0,0,0,0,0,2,0},{1,1,1,1,1,1,1,1}};
 for(caseid=0;caseid<(int)marks.size();caseid++){
  auto t=marks[caseid];neighbors.clear();lows.clear();L.clear();
  for(auto r:roots)if(dot(r,t)==4){lows.push_back(r);if(dot(r,w)==4)neighbors.push_back(r);}
  assert(neighbors.size()==27&&lows.size()==56);
  for(auto l:lows){
   U y=0,z=0;
   for(int j=0;j<(int)neighbors.size();j++){
    int q=dot(l,neighbors[j]);if(q==4)y|=bit(j);if(q!=0&&q!=4)z|=bit(j);
   }
   L.push_back({y,z});
  }
  for(int i=0;i<(int)neighbors.size();i++){
   adj[i]=neg[i]=0;allowed[i]=0;
   for(int j=0;j<(int)neighbors.size();j++){
    int q=dot(neighbors[i],neighbors[j]);if(q==4)adj[i]|=bit(j);if(q<0)neg[i]|=bit(j);
   }
   for(int j=0;j<(int)lows.size();j++)if(!(L[j].second&bit(i)))allowed[i]|=uint64_t(1)<<j;
  }
  perms.clear();seen.clear();
  for(auto r:roots)if(dot(r,w)==0&&dot(r,t)==0){
   array<int,32> p{};
   for(int j=0;j<(int)neighbors.size();j++){
    V v=neighbors[j];int q=dot(v,r);assert(q%4==0);
    for(int z=0;z<8;z++)v[z]-=(q/4)*r[z];
    p[j]=find(neighbors.begin(),neighbors.end(),v)-neighbors.begin();
    assert(p[j]<(int)neighbors.size());
   }
   perms.push_back(p);
  }
  for(h=11;h<=17;h+=2){
   k=18-h;fill(begin(ct),end(ct),0);
   visit(0,0,0,0,(uint64_t(1)<<56)-1);
   cerr<<caseid<<" "<<h;for(int j=0;j<4;j++)cerr<<" "<<ct[j];cerr<<"\n";
  }
 }
}
