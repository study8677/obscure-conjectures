#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
 int n=stoi(argv[1]),req=1+(220-17*n+15)/16,D[14]{},R[14]{},B[14]{},idx[14][14]{},P=0;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)idx[i][j]=idx[j][i]=P++;
 auto cover=[&](int upto){
  vector<pair<int,int>> forced;
  for(int i=0;i<=upto;i++)for(int j=i+1;j<n;j++){
   bool e=B[i]>>j&1;
   int co=n-(e?0:2)-D[i]-D[j]+popcount((unsigned)(B[i]&B[j]));
   if(co>=(e?7:8))forced.emplace_back(i,j);
  }
  auto rec=[&](auto&& rec,int S,int r)->bool{
   for(auto [i,j]:forced)if(!(S>>i&1)&&!(S>>j&1)){
    if(r==3)return false;
    return (!(B[i]&S)&&rec(rec,S|(1<<i),r+1)) ||
           (!(B[j]&S)&&rec(rec,S|(1<<j),r+1));
   }
   return true;
  };
  return rec(rec,0,0);
 };
 auto bip=[&](int upto){
  if(n==11)return cover(upto);
  int X[14]{},color[14]{};
  for(int i=0;i<=upto;i++)for(int j=i+1;j<n;j++){
   if(!(B[i]>>j&1))continue;
   int co=n-D[i]-D[j]+popcount((unsigned)(B[i]&B[j]));
   if(co>=7){X[i]|=1<<j;X[j]|=1<<i;}
  }
  for(int i=0;i<n;i++)if(!color[i]){
   int q[14]{i},p=0,l=1;color[i]=1;
   while(p<l){int z=q[p++];for(int w=X[z];w;w&=w-1){
    int t=countr_zero((unsigned)w);
    if(color[t]==color[z])return false;
    if(!color[t]){color[t]=-color[z];q[l++]=t;}
   }}
  }
  return true;
 };
 auto rawpsd=[&](int n0){
  __int128 M[14][14]{},d=1;
  for(int i=0;i<n0;i++)for(int j=0;j<n0;j++)M[i][j]=i==j?43:((B[i]>>j&1)?-20:1);
  for(int i=0;i<n0;i++){
   __int128 x=M[i][i];
   for(int j=i;j<n0;j++)if(M[j][j]<0)return false;
   if(x<0)return false;
   if(!x){for(int j=i+1;j<n0;j++)if(M[i][j])return false;continue;}
   for(int j=i+1;j<n0;j++)for(int k=j;k<n0;k++){auto q=(x*M[j][k]-M[i][j]*M[i][k]);assert(q%d==0);M[j][k]=M[k][j]=q/d;}
   d=x;
  }
  return true;
 };
 unordered_map<unsigned long long,bool> pc[13];
 auto psd=[&](int k){
  if(k>9)return rawpsd(k);
  unsigned long long m=0;int p=0;
  for(int i=0;i<k;i++)for(int j=i+1;j<k;j++,p++)if(B[i]>>j&1)m|=1ULL<<p;
  auto f=pc[k].find(m);if(f!=pc[k].end())return f->second;
  bool ans=rawpsd(k);pc[k].emplace(m,ans);return ans;
 };
 
 function<void(int)> fill=[&](int i){
  while(i<n&&R[i]==0){
   for(int j=i+1;j<n;j++)if(D[i]+D[j]<n-10)return;
   ++i;
  }
  if(i==n){
   if(!bip(n-1)||!psd(n))return;
   unsigned __int128 out=0;int slots[14]{};
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
    bool missing=B[i]>>j&1;
    int co=n-(missing?0:2)-D[i]-D[j]+popcount((unsigned)(B[i]&B[j]));
    if(co>(missing?7:8))return;
    int s=(missing?7:8)-co;slots[i]+=s;slots[j]+=s;
    if(!missing)out|=(unsigned __int128)1<<idx[i][j];
   }
   int sum=0;for(int i=0;i<n;i++)sum+=min(req,slots[i]/(n-4));if(sum<req*(n-3))return;
   string z;do {z+=char(48+out%10);out/=10;}while(out);reverse(z.begin(),z.end());cout<<n<<" "<<z<<"\n";return;
  }
  vector<int>C,M;
  for(int z=i+1;z<n;z++){
   bool allow=R[z]>0&&D[i]+D[z]>=n-7&&(D[i]!=5||D[z]==1),must=D[i]+D[z]<n-10;
   if(must&&!allow)return;
   if(must)M.push_back(z);else if(allow)C.push_back(z);
  }
  int k=R[i]-(int)M.size();if(k<0||k>(int)C.size())return;
  int orig=R[i];R[i]=0;
  auto toggle=[&](int z,int sign){B[i]^=1<<z;B[z]^=1<<i;R[z]+=sign;};
  for(int z:M)toggle(z,-1);
  for(int mask=0;mask<(1<<(int)C.size());++mask)if(popcount((unsigned)mask)==k){
    bool canonical=true;
    for(int j=0;j<(int)C.size();j++)if(mask>>j&1)
      for(int z=0;z<j;z++)if(!(mask>>z&1)&&D[C[z]]==D[C[j]]&&B[C[z]]==B[C[j]])canonical=false;
    if(!canonical)continue;
    for(int j=0;j<(int)C.size();j++)if(mask>>j&1)toggle(C[j],-1);
    bool ok=true;
    for(int a=0;a<=i&&ok;a++)for(int b=a+1;b<n;b++){
      bool e=B[a]>>b&1;
      int co=n-(e?0:2)-D[a]-D[b]+popcount((unsigned)(B[a]&B[b]));
      if(co>(e?7:8)){ok=false;break;}
    }
    if(ok)for(int a=i+1;a<n&&ok;a++)if(R[a]){
      int cap=0;
      for(int b=i+1;b<n;b++)if(a!=b&&R[b]&&D[a]+D[b]>=n-7)cap++;
      if(cap<R[a])ok=false;
    }
    if(ok&&bip(i)&&psd(i+1))fill(i+1);
    for(int j=0;j<(int)C.size();j++)if(mask>>j&1)toggle(C[j],1);
  }
  for(int z:M)toggle(z,1);
  R[i]=orig;
 };
 function<void(int,int)> seq=[&](int i,int d){
  if(i==n){int t=0,sum=0;for(int k=0;k<n;k++){t+=(D[k]>0);sum+=D[k];R[k]=D[k];}
    if(sum%2||sum*21>42*t+t*t||(n==11&&t<n-1))return;
    int slots=8*n*(n-1)/2-sum/2;
    for(int j=0;j<n;j++){int u=n-1-D[j];slots-=u*(u-1)/2;}
    if(slots<req*(n-3)*(n-4)/2)return;
    if(n==11&&D[0]<=2)return; // constant-degree complement: an odd saturated cycle
   if(D[0]==5&&count(D,D+n,1)<5)return;
    for(int k=1;2*k<n-7;k++){
      int l=0,r=0;
      for(int j=0;j<n;j++){
        if(D[j]<=k)l+=D[j];
        if(D[j]>=n-7-k)r+=D[j];
      }
      if(l>r)return;
    }
    for(int j=0;j<n;j++){
      int u=0;for(int k=0;k<n;k++)if(k!=j&&D[k]&&D[k]+D[j]>=n-7)++u;
      if(u<D[j])return;
    }
    fill(0);return;}
  if(i==1)d=min(d,4);
  for(int k=d;k>=0;k--){D[i]=k;seq(i+1,k);}
 };
 seq(0,n>=12?4:5);
}
