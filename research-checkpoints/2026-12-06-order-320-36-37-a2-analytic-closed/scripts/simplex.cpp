#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using I=long long;using V=array<I,6>;using M=array<V,6>;
I det(M a,int n){
 I z=1;int sign=1;
 for(int k=0;k<n-1;k++){
  if(!a[k][k]){
   int p=k+1;while(p<n&&!a[p][k])++p;
   if(p==n)return 0;swap(a[p],a[k]);sign=-sign;
  }
  I pivot=a[k][k];
  for(int i=k+1;i<n;i++)for(int j=k+1;j<n;j++){
   I t=a[i][j]*pivot-a[k][j]*a[i][k];
   assert(t%z==0); a[i][j]=t/z;
  }
  z=pivot;
 }
 return sign*a[n-1][n-1];
}
int main(){
 vector<pair<int,int>>pairs;
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)pairs.push_back({i,j});
 vector<array<int,6>> perms;array<int,6> p{0,1,2,3,4,5};do{perms.push_back(p);}while(next_permutation(p.begin(),p.end()));
 M G{};for(int i=0;i<6;i++)G[i][i]=18;
 I nodes=0,sing=0,ordered=0,can=0,sq=0;
 auto run=[&](auto&&self,int k,int budget)->void{
  if(k<15){
   auto [i,j]=pairs[k];int lo=i==0&&j>1?G[i][j-1]+4:0;
   for(int b=lo;b<=budget;b++){G[i][j]=G[j][i]=b-4;self(self,k+1,budget-b);}
   return;
  }
  if(budget>5)return;
  nodes++;if(det(G,6)!=0)return;sing++;
  I D=det(G,5);if(D<=0)return;
  // Positive dependence with all six coordinates nonzero; using Cramer's rule
  // on the leading five Gram entries. Positive definite follows from H=22I+E
  // positive definite and G=H-4J singular.
  V w{};w[5]=D;
  for(int i=0;i<5;i++){M B=G;for(int j=0;j<5;j++)B[j][i]=-G[j][5];w[i]=det(B,5);}
  I sum=accumulate(w.begin(),w.end(),0LL);
  for(I x:w)if(x<=0 || 11*x<sum || 11*x>2*sum)return;
  ordered++;
  for(auto q:perms)for(auto [i,j]:pairs){
   if(G[q[i]][q[j]]<G[i][j])return;
   if(G[q[i]][q[j]]>G[i][j])break;
  }
  can++;
  I u=D;for(I p:{2,3,5,19})while(u%p==0)u/=p;
  I rt=1;while(rt*rt<u)rt++;if(rt*rt!=u)return;
  sq++;
  for(auto [i,j]:pairs)cout<<G[i][j]<<' ';
  cout<<"D "<<D<<" weights";for(I x:w)cout<<' '<<x;cout<<'\n';
 };
 run(run,0,11);
 cerr<<"visited "<<nodes<<" singular "<<sing<<" positive "<<ordered<<" canonical "<<can<<" squareclass "<<sq<<"\n";
}
