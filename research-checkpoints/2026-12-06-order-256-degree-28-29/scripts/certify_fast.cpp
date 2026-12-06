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

using Y=array<I,dim>;
I dot(const Y&y,const V&x){I a=0;for(int j=0;j<dim;j++)a+=y[j]*x[j];return a;}
Y plane(R t, int alpha,int beta,int low,int high){
 Y y={-low,-high};
 for(int i=0;i<r;i++)y[2+i]=beta*t[i];
 int j=2+r;
 for(int i=0;i<r;i++)for(int k=i;k<r;k++)y[j++]=alpha*t[i]*t[k]*(i==k?1:2);
 return y;
}

constexpr int cd=dim+r*(r+1)+r;
using X=array<I,cd>;
__int128 pd(const X&a,const X&b,int len){__int128 v=0;for(int i=0;i<len;i++)v+=(__int128)a[i]*b[i];return v;}
int main(int argc,char**argv){
 if(argc<2)return 2;
 const string label=argv[argc-1];N0=245;
 if(label=="245-38-40-2-95"){A0=2;B0=35;C0=42;D0=38;H0=40;Nh=95;}
 else if(label=="245-39-40-10-201"){A0=10;B0=28;C0=42;D0=39;H0=40;Nh=201;}
 else if(label=="252-45-46-2-152"){N0=252;A0=2;B0=42;C0=48;D0=45;H0=46;Nh=152;}
 else if(label=="256-28-29-2-168"){N0=256,A0=2,B0=24,C0=32,D0=28,H0=29,Nh=168;}
 else if(label=="256-41-42-8-160"){N0=256,A0=8,B0=32,C0=44,D0=41,H0=42,Nh=160;}
 else if(label=="256-45-46-4-144"){N0=256,A0=4,B0=40,C0=48,D0=45,H0=46,Nh=144;}
 else return 2;
 Nl=N0-Nh;int g=gcd(N0,B0*C0);sc=N0/g;off=B0*C0/g;shift=mod(-off,sc);S=sc*(B0-A0)*(C0-A0);
 for(int t=0;t<2;t++){int d=t?H0:D0;q[t]=sc*(d*d+d-(B0+C0)*d+B0*C0)-off;}
 ifstream cert(argv[1]);assert(cert);
 I want=-1,prev=-1;
 char kind='?';X y{};
 auto next=[&](){
   if(!(cert>>want)){assert(cert.eof());want=-1;return;}
   assert(want>prev);prev=want;cert>>kind;
   assert(kind=='m'||kind=='p');
   int len=kind=='m'?dim:cd;
   y={};for(int i=0;i<len;i++)cert>>y[i];
   assert(cert);
 };
 next();
 ios::sync_with_stdio(false);cin.tie(nullptr);
 string line;I total=0,hit=0;
 while(getline(cin,line)){
  ++total;I id;istringstream in(line);R G[r];I D;int k,L,H;
  in>>id;assert(want<0||id<=want);
  if(id!=want){cout<<line<<'\n';continue;}
  ++hit;
  for(auto &v:G)for(int &x:v)in>>x;
  in>>D>>k>>L>>H;
  assert(in&&D>0&&0<=k&&k<=r);
  X b={Nl,Nh};
  for(int i=0;i<r;i++)b[2+i]=-N0*shift/sc;
  int z=2+r;for(int i=0;i<r;i++)for(int j=i;j<r;j++){I m=I(S)*G[i][j]+N0*shift*shift;assert(m%(sc*sc)==0);b[z++]=m/(sc*sc);}
  for(int i=0;i<r;i++){
    auto a=col(i>=k,G[i]);for(int j=0;j<dim;j++)b[j]-=a[j];
    int degree=(((i>=k))?H0:D0);int p=dim+(r+1)*i;
    b[p]=degree;
    for(int j=0;j<r;j++)b[p+1+j]=((degree-A0)*(G[i][j]-shift)-A0*shift)/sc;
    b[dim+r*(r+1)+i]=1;
  }
  vector<X> cols; vector<V> basic;
  for(int v=0;v<L+H+r;v++){
   int t;R x{};
   int own=(v>=L+H?v-L-H:-1);
   if(own<0){t=(v>=L);for(int &j:x)in>>j;}else{t=(own>=k);x=G[own];}
   array<int,r> M{};bool ok=true;
   for(int i=0;i<r;i++){
    M[i]=modes(x[i],((t)?H0:D0),(((i>=k))?H0:D0));
    if(!M[i]&&i!=own){ok=false;break;}
   }
   if(!ok)continue;
   auto A=col(t,x);
   basic.push_back(A);
   if(kind=='m')continue;
   for(int fixed=0;fixed<=(own>=0);fixed++){
    for(int mask=0;mask<(1<<r);mask++){
     bool good=true;
     for(int i=0;i<r;i++){
      int bit=(mask>>i)&1;
      if(fixed&&i==own){if(bit){good=false;break;}}
      else if(!(M[i]&(1<<bit))){good=false;break;}
     }
     if(!good)continue;
     X a{};
     if(!fixed)copy(A.begin(),A.end(),a.begin());
     else a[dim+r*(r+1)+own]=1;
     for(int i=0;i<r;i++)if((mask>>i)&1){
      int j=dim+(r+1)*i;a[j]=1;
      for(int k=0;k<r;k++)a[j+1+k]=(x[k]-shift)/sc;
     }
     cols.push_back(a);
    }
   }
  }
  if(kind=='m'){
    assert(pd(y,b,dim)<0);
    for(auto &col:basic){
      X q{};copy(col.begin(),col.end(),q.begin());assert(pd(y,q,dim)>=0);
    }
  }else{
    assert(pd(y,b,cd)<0);
    for(auto &col:cols)assert(pd(y,col,cd)>=0);
  }
  next();
 }
 assert(want<0);
 cerr<<"full filtered count "<<total<<"; checked exact m/p "<<hit<<"; auxiliary "<<total-hit<<'\n';
}
