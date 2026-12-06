#include <bits/stdc++.h>
using namespace std;using I=long long;
using V=array<I,4>;
int n=320,d,h,a,b,c,S,counts[2],offs,sc,off0;
I dot(V a,V b){return inner_product(a.begin(),a.end(),b.begin(),0LL);}
bool allowed(I p,int t,int s){
 I x=t?h:d,y=s?h:d; 
 for(I e:{0,1}){
  if ((p+offs)%sc) return false; I w=(p+offs)/sc+(x+y-b-c)*e;
  if(w<0||w>min(x,y)-e)continue;
  bool ok=true;
  for(auto [l,r]:{pair{b,c},pair{a,c},pair{a,b}}){
   I z=n*(w-(x+y-l-r)*e)-l*r;
   auto diag=[&](I k){return n*(k*k+k-(l+r)*k+l*r)-l*r;};
   if(z*z>diag(x)*diag(y)){ok=false;break;}
  }
  if(ok)return true;
 }
 return false;
}
int main(int argc,char**argv){
 if(argc!=7)return 2;
 int x[6];for(int i=0;i<6;++i)x[i]=atoi(argv[i+1]);
 d=x[0];h=x[1];a=x[2];b=x[3];c=x[4];counts[1]=x[5];counts[0]=n-counts[1];
 int g=gcd(b*c,n);offs=b*c/g;sc=n/g;off0=(sc-offs%sc)%sc;S=sc*(b-a)*(c-a);

 vector<V>dir;
 for(I i=-1;i<=1;i++)for(I j=-1;j<=1;j++)for(I k=-1;k<=1;k++)for(I l=-1;l<=1;l++){
  V u{i,j,k,l};auto e=find_if(u.begin(),u.end(),[](I x){return x;});
  if(e!=u.end()&&*e>0)dir.push_back(u);
 }
 map<string,I>stats;string line;I id=0;
 while(getline(cin,line)){
  ++id;istringstream r(line);array<V,4>G;
  for(auto &u:G)for(auto &i:u)r>>i;
  I D;int cut,L,H;r>>D>>cut>>L>>H;
  int type[4],ct[2]{counts[0]-cut,counts[1]-(4-cut)};
  bool bad=false;
  for(int i=0;i<4;i++)type[i]=i>=cut;
  for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if(!allowed(G[i][j],type[i],type[j]))bad=true;
  if(bad){stats["basis"]++;continue;}
  vector<V>C[2];
  for(int s=0;s<2;s++)for(int i=0;i<(s?H:L);i++){
   V u;for(auto &x:u)r>>x;
   bool ok=true;for(int j=0;j<4;j++)if(!allowed(u[j],s,type[j]))ok=false;
   if(ok)C[s].push_back(u);
  }
  for(int i=0;i<4;i++)C[type[i]].push_back(G[i]);
  if(C[0].empty()||C[1].empty()){stats["empty"]++;continue;}
  for(V u:dir){
   I t1=0,t2=0;
   for(int i=0;i<4;i++){I x=dot(u,G[i]);t1-=x;t2+=S*u[i]*x-x*x;}
   I l[2],h[2];
   for(int s=0;s<2;s++){
    l[s]=1LL<<40;h[s]=-l[s];for(V w:C[s]){I z=dot(u,w);l[s]=min(l[s],z);h[s]=max(h[s],z);}
   }
   I low=max(l[0]*ct[0],t1-h[1]*ct[1]),high=min(h[0]*ct[0],t1-l[1]*ct[1]);
   if(low>high){bad=true;break;}
   I x=(l[0]+h[0]>l[1]+h[1])?high:low;
   I up=(l[0]+h[0])*x-l[0]*h[0]*ct[0]+(l[1]+h[1])*(t1-x)-l[1]*h[1]*ct[1];
   if(t2>up){bad=true;break;}
  }
  if(bad){stats["scalar"]++;continue;}
  if(!bad){stats["retain"]++;cout<<id<<" "<<line<<"\n";}
 }
 for(auto [k,v]:stats)cerr<<k<<" "<<v<<"\n";
}
