#include <bits/stdc++.h>
using namespace std;
using I=long long;
constexpr int r=4,dim=16;
int A0,B0,C0,D0,H0,N0=225,Nh,Nl,sc,off,shift,S,q[2];
using V=array<int,dim>;
using R=array<int,r>;
int mod(I x,int p){int t=x%p;return t<0?t+p:t;}
int powm(int a,int k,int p){I z=1,x=a;while(k){if(k&1)z=z*x%p;x=x*x%p;k>>=1;}return z;}
bool possible(const vector<V>&vs,V target,int p){
 V piv[dim]{};
 for(auto v:vs){
  for(int j=0;j<dim;j++)v[j]=mod(v[j],p);
  for(int j=0;j<dim;j++)if(v[j]){
   if(!piv[j][j]){
    int b=powm(v[j],p-2,p);
    for(int l=j;l<dim;l++)piv[j][l]=mod(I(b)*v[l],p);
    break;
   }
   int b=v[j];for(int l=j;l<dim;l++)v[l]=mod(v[l]-I(b)*piv[j][l],p);
  }
 }
 for(int j=0;j<dim;j++)target[j]=mod(target[j],p);
 for(int j=0;j<dim;j++)if(target[j]){
  if(!piv[j][j])return false;
  int b=target[j];for(int l=j;l<dim;l++)target[l]=mod(target[l]-I(b)*piv[j][l],p);
 }
 return true;
}
int modes(I p,int d,int f){
 if((p+off)%sc)return 0;
 int m=0;
 for(int e=0;e<=1;e++){
  I w=(p+off)/sc+(d+f-B0-C0)*e;
  if(w<0||w>min(d,f)-e)continue;
  bool ok=true;
  for(auto [b,c]:{pair{B0,C0},pair{A0,C0},pair{A0,B0}}){
   I X=N0*(w-(d+f-b-c)*e)-b*c;
   auto D=[&](int u){return I(N0)*(u*u+u-(b+c)*u+b*c)-b*c;};
   if(X*X>D(d)*D(f)){ok=false;break;}
  }
  if(ok)m|=1<<e;
 }
 return m;
}
V col(int t,R x){
 V a{};a[t]=1;
 for(int i=0;i<r;i++){assert((x[i]-shift)%sc==0);x[i]=(x[i]-shift)/sc;a[2+i]=x[i];}
 int j=2+r;for(int i=0;i<r;i++)for(int k=i;k<r;k++)a[j++]=x[i]*x[k];return a;
}
int main(int argc,char**argv){
 if(argc!=2)return 2;string key=argv[1];
 if(key=="225-27-root5")A0=5,B0=21,C0=30,D0=27,H0=28,Nh=41;
 else if(key=="225-27-root6")A0=6,B0=20,C0=30,D0=27,H0=28,Nh=99;
 else if(key=="225-36-37")A0=5,B0=30,C0=39,D0=36,H0=37,Nh=104;
 else if(key=="243-33-34")N0=243,A0=5,B0=27,C0=36,D0=33,H0=34,Nh=11;
 else if(key=="245-38-40-2-95")N0=245,A0=2,B0=35,C0=42,D0=38,H0=40,Nh=95;
 else if(key=="245-39-40-10-201")N0=245,A0=10,B0=28,C0=42,D0=39,H0=40,Nh=201;
 else if(key=="252-45-46-2-152")N0=252,A0=2,B0=42,C0=48,D0=45,H0=46,Nh=152;
 else if(key=="256-28-29-2-168")N0=256,A0=2,B0=24,C0=32,D0=28,H0=29,Nh=168;
 else if(key=="256-41-42-8-160")N0=256,A0=8,B0=32,C0=44,D0=41,H0=42,Nh=160;
 else if(key=="256-45-46-4-144")N0=256,A0=4,B0=40,C0=48,D0=45,H0=46,Nh=144;
 else return 2;
 Nl=N0-Nh;int g=gcd(N0,B0*C0);
 sc=N0/g;off=B0*C0/g;shift=mod(-off,sc);S=sc*(B0-A0)*(C0-A0);
 for(int t=0;t<2;t++){int d=t?H0:D0;q[t]=sc*(d*d+d-(B0+C0)*d+B0*C0)-off;}
 ios::sync_with_stdio(false);cin.tie(nullptr);
 const int primes[]={65521,2,3,5,7,11,13,17,19,23,29,31};
 for(int p:primes)for(int j=2;j*j<=p;j++)assert(p%j);
 string line;I id=-1;map<int,I>counts;
 while(getline(cin,line)){
  ++id;istringstream in(line);R G[r];I D;int k,L,H;
  for(auto &v:G)for(int &x:v)in>>x;
  in>>D>>k>>L>>H;
  assert(in&&D>0&&0<=k&&k<=r);
  int reject=0;
  for(int i=0;i<r;i++)for(int j=i+1;j<r;j++)
   if(!modes(G[i][j],(((i>=k))?H0:D0),(((j>=k))?H0:D0)))reject=-1;
  if(reject){++counts[reject];continue;}
  V b={Nl,Nh};assert((N0*shift)%sc==0);for(int i=0;i<r;i++)b[2+i]=-N0*shift/sc;
  int z=2+r;for(int i=0;i<r;i++)for(int j=i;j<r;j++){I m=I(S)*G[i][j]+N0*shift*shift;assert(m%(sc*sc)==0);b[z++]=m/(sc*sc);}
  for(int i=0;i<r;i++){
   auto a=col(i>=k,G[i]);for(int j=0;j<dim;j++)b[j]-=a[j];
  }
  vector<V> cols;array<int,r> nb{};
  for(int j=0;j<r;j++)for(int i=0;i<r;i++)
   if(i!=j && (modes(G[i][j],(((i>=k))?H0:D0),(((j>=k))?H0:D0))&2))nb[i]++;
  array<int,2> pop{};
  for(int v=0;v<L+H+r;v++){
   int t;R x{};
   if(v<L+H){t=(v>=L);for(int &j:x)in>>j;}else{t=(v-L-H>=k);x=G[v-L-H];}
   array<int,r> m{};
   bool ok=true;
   for(int i=0;i<r;i++)if(v!=L+H+i){
    m[i]=modes(x[i],((t)?H0:D0),(((i>=k))?H0:D0));
    if(!m[i]){ok=false;break;}
   }else m[i]=modes(q[t],((t)?H0:D0),((t)?H0:D0));
   if(!ok)continue;
   int norm=q[t],rem=S*norm;
   for(int h:x)rem-=h*h;
   if(rem<0){reject=-3;break;}
   int cap=min(b[t],rem/(norm*norm));
   if(!modes(norm,((t)?H0:D0),((t)?H0:D0)))cap=min(cap,1-(v>=L+H));
   if(cap<=0)continue;
   pop[t]+=cap;
   for(int j=0;j<r;j++)if(m[j]&2)nb[j]+=cap;
   cols.push_back(col(t,x));
  }
  if(!reject){
   for(int t=0;t<2;t++)if(pop[t]<b[t])reject=-2;
   for(int i=0;i<r;i++)if(nb[i]<(((i>=k))?H0:D0))reject=-2;
  }
  if(!reject)for(int p:primes)if(!possible(cols,b,p)){reject=p;break;}
  ++counts[reject];if(!reject)cout<<id<<' '<<line<<'\n';
 }
 for(auto [u,v]:counts)cerr<<u<<' '<<v<<'\n';
}
