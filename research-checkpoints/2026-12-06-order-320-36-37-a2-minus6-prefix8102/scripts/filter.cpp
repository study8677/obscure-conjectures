#include <bits/stdc++.h>
using namespace std;using I=long long;
constexpr int RANK=5,DIM=2+RANK+RANK*(RANK+1)/2;
using V=array<I,RANK>;using F=array<I,DIM>;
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
F features(V w,int t){
 F z{};z[t]=1;for(auto &x:w){assert((x-off0)%sc==0);x=(x-off0)/sc;}for(int i=0;i<RANK;i++)z[2+i]=w[i];int j=2+RANK;
 for(int i=0;i<RANK;i++)for(int k=i;k<RANK;k++)z[j++]=w[i]*w[k];return z;
}
I mod(I q,I m){return ((q%m)+m)%m;}
bool possible_mod(const vector<F>& pool,F rhs,I p){
 array<F,DIM>B{};bool used[DIM]{};
 auto reduce=[&](F t,bool insert){
  for(auto &x:t)x=mod(x,p);
  for(int j=0;j<DIM;j++)if(t[j]){
   if(!used[j]){
    if(!insert)return false;
    I inv=1;while((inv*t[j])%p!=1)++inv;
    for(I &x:t)x=x*inv%p;
    B[j]=t;used[j]=1;return true;
   }
   for(int k=j+1;k<DIM;k++)t[k]=mod(t[k]-t[j]*B[j][k],p);
   t[j]=0;
  }
  return true;
 };
 for(F t:pool)reduce(t,true);return reduce(rhs,false);
}

bool ringcheck(const vector<F>& cols,F rhs,I p,I m){
 int M=cols.size(), r=DIM;
 vector<vector<I>> A(r, vector<I>(M+1));
 for(int i=0;i<r;i++){
  for(int j=0;j<M;j++)A[i][j]=mod(cols[j][i],m);
  A[i][M]=mod(rhs[i],m);
 }
 int start=0;
 while(start<r && m>1){
   int x=-1,y=-1;
   for(int i=start;i<r&&x==-1;i++)for(int j=start;j<M;j++)if(A[i][j]%p){x=i;y=j;break;}
   if(x<0){
     for(int i=start;i<r;i++)if(A[i][M]%p)return false;
     for(int i=start;i<r;i++)for(int j=start;j<=M;j++)A[i][j]/=p;
     m/=p;continue;
   }
   swap(A[x],A[start]);for(int i=start;i<r;i++)swap(A[i][y],A[i][start]);
   I h=A[start][start],q=1;
   while(mod(h*q,m)!=1)++q;
   for(int j=start;j<=M;j++)A[start][j]=mod(A[start][j]*q,m);
   for(int i=start+1;i<r;i++){
      I q=A[i][start];
      if(q)for(int j=start;j<=M;j++)A[i][j]=mod(A[i][j]-q*A[start][j],m);
   }
   ++start;
 }
 return true;
}
int main(int argc,char**argv){
 if(argc!=7)return 2;
 int x[6];for(int i=0;i<6;++i)x[i]=atoi(argv[i+1]);
 d=x[0];h=x[1];a=x[2];b=x[3];c=x[4];counts[1]=x[5];counts[0]=n-counts[1];
 int g=gcd(b*c,n);offs=b*c/g;sc=n/g;off0=(sc-offs%sc)%sc;S=sc*(b-a)*(c-a);

 vector<V>dir;
 V w{};function<void(int)> add=[&](int j){
   if(j<RANK){for(I x=-1;x<=1;++x){w[j]=x;add(j+1);}return;}
   auto e=find_if(w.begin(),w.end(),[](I x){return x;});
   if(e!=w.end()&&*e>0)dir.push_back(w);
 };
 add(0);
 map<string,I>stats;string line;I id=0;
 while(getline(cin,line)){
  ++id;istringstream r(line);array<V,RANK>G;
  for(auto &u:G)for(auto &i:u)r>>i;
  I D;int cut,L,H;r>>D>>cut>>L>>H;
  int type[RANK],ct[2]{counts[0]-cut,counts[1]-(RANK-cut)};
  bool bad=false;
  for(int i=0;i<RANK;i++)type[i]=i>=cut;
  for(int i=0;i<RANK;i++)for(int j=i+1;j<RANK;j++)if(!allowed(G[i][j],type[i],type[j]))bad=true;
  if(bad){stats["basis"]++;continue;}
  vector<V>C[2];
  for(int s=0;s<2;s++)for(int i=0;i<(s?H:L);i++){
   V u;for(auto &x:u)r>>x;
   bool ok=true;for(int j=0;j<RANK;j++)if(!allowed(u[j],s,type[j]))ok=false;
   if(ok)C[s].push_back(u);
  }
  for(int i=0;i<RANK;i++)C[type[i]].push_back(G[i]);
  if(C[0].empty()||C[1].empty()){stats["empty"]++;continue;}
  for(V u:dir){
   I t1=0,t2=0;
   for(int i=0;i<RANK;i++){I x=dot(u,G[i]);t1-=x;t2+=S*u[i]*x-x*x;}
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
  vector<F>cols;
  for(int s=0;s<2;s++)for(auto u:C[s])cols.push_back(features(u,s));
  F rhs{};rhs[0]=counts[0];rhs[1]=counts[1];assert(n*off0%sc==0);for(int i=2;i<2+RANK;++i)rhs[i]=-n*off0/sc;int pos=2+RANK;
  for(int i=0;i<RANK;i++)for(int j=i;j<RANK;j++){I z=S*G[i][j]+n*off0*off0;assert(z%(sc*sc)==0);rhs[pos++]=z/(sc*sc);}
  for(int i=0;i<RANK;i++){
   F t=features(G[i],type[i]);for(int j=0;j<DIM;j++)rhs[j]-=t[j];
  }
  for(I p:{2,3,5,7,11,13,17,19,23,29,31})if(!possible_mod(cols,rhs,p)){
   stats["mod"+to_string(p)]++;bad=true;break;
  }
  if(!bad)for(auto [p,m]:{pair{2LL,512LL},pair{3LL,81LL},pair{5LL,125LL},pair{7LL,49LL},pair{11LL,121LL}}){
    if(!ringcheck(cols,rhs,p,m)){stats["ring"+to_string(m)]++;bad=true;break;}
  }
  if(!bad){stats["retain"]++;cout<<id<<" "<<line<<"\n";}
 }
 for(auto [k,v]:stats)cerr<<k<<" "<<v<<"\n";
}
