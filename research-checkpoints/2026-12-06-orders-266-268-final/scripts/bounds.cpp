#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
constexpr int W=31,E=36;
int C(int n){return n*(n-1)/2;}
struct Job {
 int k,A,B,p,q,c,n,ca,cb,U,T,s,need;
 vector<pair<int,int>> types;
 vector<int> mxr,mx2;
 int caps[25];
 bool go(int j,int na,int nb,int h,int sumcaps){
  int r=na+nb;
  if(h==k){
   int v[25];copy(caps,caps+k,v);sort(v,v+k);
   int e=sumcaps/2,pref=0;
   for(int m=0;m<=k;m++){
    e=min(e,pref+C(k-m));
    if(m<k)pref+=v[m];
   }
   return U+r+e>=T&&r+2*e>=k*W-s;
  }
  if(j==n||r+(k-h)*mxr[j]<need||2*r+sumcaps+(k-h)*mx2[j]<2*(T-U))return false;
  for(int i=j;i<n;i++){
    auto [a,b]=types[i];
    if(na+a>ca||nb+b>cb)continue;
    caps[h]=min(k-1,W-a-b);
    if(go(i,na+a,nb+b,h+1,sumcaps+caps[h]))return true;
  }
  return false;
 }
 void run() {
  ca=(A-1)*(E-(A-2))+2*p-c;cb=(B-1)*(E-(B-2))+2*q-c;
  U=C(A-1)+C(B-1)+c-p-q;T=769-k/2;s=154-4*k;
  need=max({T-U-C(k),k*W-s-2*C(k),2*(T-U)-k*W});
  mxr.assign(n+1,0);mx2.assign(n+1,0);
  for(int i=n-1;i>=0;i--){
   int r=types[i].first+types[i].second;
   assert(r<=W);
   mxr[i]=max(r,mxr[i+1]);mx2[i]=max(2*r+min(k-1,W-r),mx2[i+1]);
  }
  bool possible=ca+cb>=need&&go(0,0,0,0,0);
  cout<<k<<" "<<A<<" "<<B<<" "<<p<<" "<<q<<" "<<c<<" "<<possible<<"\n";
 }
};
int main(){
 Job j;
 while(cin>>j.k>>j.A>>j.B>>j.p>>j.q>>j.c>>j.n){
  j.types.resize(j.n);for(auto &[a,b]:j.types)cin>>a>>b;
  j.run();
 }
}
