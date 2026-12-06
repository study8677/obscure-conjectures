#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
 int n=stoi(argv[1]),D[10]{},R[10]{},B[10]{},idx[10][10]{},P=0;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)idx[i][j]=idx[j][i]=P++;
 function<void(int)> fill=[&](int i){
  while(i<n&&R[i]==0){
   for(int j=i+1;j<n;j++)if(D[i]+D[j]<n-7)return;
   ++i;
  }
  if(i==n){
   uint64_t out=0;
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
    bool missing=B[i]>>j&1;
    int co=n-(missing?0:2)-D[i]-D[j]+popcount((unsigned)(B[i]&B[j]));
    if(co>(missing?4:5))return;
    if(!missing)out|=1ULL<<idx[i][j];
   }
   cout<<n<<" "<<out<<"\n";return;
  }
  vector<int>C,M;
  for(int z=i+1;z<n;z++){
   bool allow=R[z]>0&&D[i]+D[z]>=n-4,must=D[i]+D[z]<n-7;
   if(must&&!allow)return;
   if(must)M.push_back(z);else if(allow)C.push_back(z);
  }
  int k=R[i]-(int)M.size();if(k<0||k>(int)C.size())return;
  int orig=R[i];R[i]=0;
  auto toggle=[&](int z,int sign){B[i]^=1<<z;B[z]^=1<<i;R[z]+=sign;};
  for(int z:M)toggle(z,-1);
  for(int mask=0;mask<(1<<(int)C.size());++mask)if(popcount((unsigned)mask)==k){
    for(int j=0;j<(int)C.size();j++)if(mask>>j&1)toggle(C[j],-1);
    fill(i+1);
    for(int j=0;j<(int)C.size();j++)if(mask>>j&1)toggle(C[j],1);
  }
  for(int z:M)toggle(z,1);
  R[i]=orig;
 };
 function<void(int,int)> seq=[&](int i,int d){
  if(i==n){int t=0,sum=0;for(int k=0;k<n;k++){t+=(D[k]>0);sum+=D[k];R[k]=D[k];}
    if(sum%2||sum*24>48*t+t*t)return;
    fill(0);return;}
  for(int k=d;k>=0;k--){D[i]=k;seq(i+1,k);}
 };
 seq(0,4);
}
