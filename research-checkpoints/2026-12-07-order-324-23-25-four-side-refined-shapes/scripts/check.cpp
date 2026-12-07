#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Z=__int128_t;
using I=long long;
using U=uint64_t;
using D=array<int,4>;
using M=array<array<I,4>,4>;
constexpr int A=4, MINB=16, MAXB=53;
int DEL;
array<int,16> cnt{};
struct Case{array<U,5>want{},ok{};U all=0;};
Case Q[MAXB+1];
int cap=17;
vector<int> masks={15,7,11,13,14,3,5,6,9,10,12};
int pc(int t){return __builtin_popcount(t);}
Z det(const M&m,int t){
 int a=__builtin_ctz(t),r=t^(1<<a);
 if(!r)return m[a][a];
 Z d=0;
 int s=1;
 for(int j=r|(1<<a);j;j&=j-1){
  // Row and column subsets differ except on the first cofactor.
  int b=__builtin_ctz(j);
  int rr[3],cc[3],n=0,k=0;
  for(int v=0;v<4;v++){
   if((r>>v)&1)rr[n++]=v;
   if(((t^(1<<b))>>v)&1)cc[k++]=v;
  }
  Z z=0;
  if(n==1)z=m[rr[0]][cc[0]];
  else if(n==2)z=Z(m[rr[0]][cc[0]])*m[rr[1]][cc[1]]-Z(m[rr[0]][cc[1]])*m[rr[1]][cc[0]];
  else {
   const auto &u=m[rr[0]],&v=m[rr[1]],&w=m[rr[2]];
   int x=cc[0],y=cc[1],q=cc[2];
   z=Z(u[x])*(Z(v[y])*w[q]-Z(v[q])*w[y])
     -Z(u[y])*(Z(v[x])*w[q]-Z(v[q])*w[x])
     +Z(u[q])*(Z(v[x])*w[y]-Z(v[y])*w[x]);
  }
  d+=s*Z(m[a][b])*z;s=-s;
 }
 return d;
}
int modes(const M&m){
 array<Z,5> f{1,0,0,0,0};
 for(int t=1;t<16;t++)f[pc(t)]+=det(m,t);
 int p=0,sgn=1;
 for(int j=1;j<=4;j++)if(f[j]){
  int s=((f[j]>0)==(j%2==0))?1:-1;
  p+=(s!=sgn);sgn=s;
 }
 return p;
}
int inertia(M mat,int n){
 if(!n)return 0;
 // Independent exact congruence via rational-free pivot on 128-bit.
 array<array<Z,4>,4> a{};
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)a[i][j]=mat[i][j];
 int out=0;
 for(int k=0;k<n;k++){
  int i=k;
  while(i<n&&!a[i][i])i++;
  if(i==n){
   int u=-1,v=-1;
   for(int x=k;x<n&&u<0;x++)for(int y=x+1;y<n;y++)if(a[x][y]){u=x;v=y;break;}
   if(u<0)return out;
   Z cross=a[u][v];
   for(int h=k;h<n;h++)if(h!=v){a[v][h]+=a[u][h];a[h][v]=a[v][h];}
   a[v][v]+=2*cross;
   i=v;
  }
  if(i!=k){swap(a[i],a[k]);for(int j=0;j<n;j++)swap(a[j][i],a[j][k]);}
  Z v=a[k][k];assert(v);
  out+=v>0;
  // Positive scaling. Normalize by shared factor after each step.
  for(int x=k+1;x<n;x++)for(int y=k+1;y<n;y++)a[x][y]=(v*a[x][y]-a[x][k]*a[k][y])*(v>0?1:-1);
  Z g=0;
  for(int x=k+1;x<n;x++)for(int y=x;y<n;y++){
   Z h=a[x][y];if(h<0)h=-h;
   while(h){Z r=g%h;g=h;h=r;}
  }
  if(g>1)for(int x=k+1;x<n;x++)for(int y=k+1;y<n;y++)a[x][y]/=g;
 }
 return out;
}
int upper(int n,int b){
 const int v=A+b,L=v<26?5:4,D=12*v-A*b,C=L*L*A*A;
 auto forbid=[=](int j){return ((L-4+j)*v-2*L*L)*D+2*C>0;};
 if(n<L-1||((4-L)*v+L*L)*D<C)return 0;
 if(forbid(0))return 1;
 if(forbid(1))return n/(L-1);
 if(forbid(2))return n*(n-1)/((L-1)*(L-2));
 return 103;
}
U interval(int lo,int hi){
 if(lo>hi)return 0;
 U u=hi==63?~U(0):(U(1)<<(hi+1))-1;
 return u^((U(1)<<lo)-1);
}
U kset(int d,int n,int b){
 const int t=b+4<26?14:13;
 if(d<t)return ~U(0);
 if(d>t)return U(1)<<d;
 return interval(t,min(63,t+upper(n,b)));
}
bool connected(const M&mat){
 int reach=1;
 for(int t=0;t<3;t++)for(int i=0;i<4;i++)if(reach&(1<<i))
  for(int j=0;j<4;j++)if(i!=j&&mat[i][j])reach|=1<<j;
 return reach==15;
}
U K[MAXB+1][18][18]={},degree_allowed[MAXB+1][18]={};
bool pair_ok(int d,int e,int b,int k){
 int v=b+4,L=v>=26?4:5;
 int h=d+e-2,l=25-h;
 auto c2=[](int n){return n*(n-1)/2;};
 auto cost=[&](int d,int j){
  if(d<L)return l*(d-1);
  if(j<d||(d>=L+10&&j!=d))return -100000;
  int u=min(d-1,L-1),c=l*u+min(l,j-d)*(min(d-1,9)-u);
  if(v>=33&&d>=14)c=min(c,2*l+min(l,(d-1)/3));
  return c;
 };
 return l>=0&&d*e<=145&&c2(d-1)+c2(e-1)+cost(d,k)+cost(e,27-k)+c2(l)>=156+h;
}
bool extra(const D&d,int b,int k){
 int v=b+4,L=v>=26?4:5;int H=0;
 for(int i=0;i<4;i++){
  if(d[i]>=L&&d[i]>k)return false;
  if(v>=33&&d[i]==15)return false;
  if(d[i]==16)H|=1<<i;
 }
 if(v>=33){
  long long D0=12*v-4*b,z4=v-16,z3=v-12;
  long long r4=16*D0-z4*z4,r3=(v+9)*D0-z3*z3,u=(v-12)*D0+z4*z3;
  if((r4<0||r3<0||(u>0&&u*u>r4*r3))&&d[3]>13)return false;
 }
 int ll=27-k;array<int,4> neg{};array<int,16> HC{},lo{},hi{};
 for(int m=1;m<16;m++)if(cnt[m]){
  int e=pc(m);int dem=max(0,e-ll);
  if((e==L-1&&ll<L-2)||(e==L-2&&ll<L-3))return false;
  if(L==4&&e==3&&dem&&cnt[m]>1)return false;
  for(int i=0;i<4;i++)if(m>>i&1){
   if(!pair_ok(d[i],e,b,k))return false;
   neg[i]+=cnt[m]*dem;
  }
  int g=m&H;if(g){
   HC[g]+=cnt[m];
   lo[g]+=e==1?cnt[m]:0;
   hi[g]=max(hi[g],e);
  }
 }
 for(int i=0;i<4;i++)if(d[i]>=L&&neg[i]>(L-1)*(k-d[i]))return false;
 for(int g=1;g<16;g++)if(HC[g]){
  int n=HC[g],e=hi[g];
  if(n!=7&&n!=8&&n!=9&&n!=16)return false;
  if(n<16&&e>n-6)return false;
  if(n==16&&e>3)return false;
  if(n==16&&L==4&&e==3&&lo[g]<7)return false;
 }
 // Lexicographic canonicalization within equal-degree blocks.
 return true;
}
int active;
void leaves(int used,const D&d,const M&mat){
 if(!connected(mat))return;
 for(int b=MINB;b<=MAXB;b++){
  auto &q=Q[b]; if(!q.all)continue;
  auto s=b-used;
  if(s<0||s>68-used-DEL)continue;
  int lim=min(17,b);
  while(lim>0&&!(degree_allowed[b][lim]&q.all))--lim;
  if(b+DEL>4*lim||*max_element(d.begin(),d.end())>lim)continue;
  for(int x0=max(0,s-3*lim+d[1]+d[2]+d[3]);x0<=min(s,lim-d[0]);x0++){
   int D0=d[0]+x0;U a0=q.all&K[b][D0][x0];if(!a0)continue;
   for(int x1=max(0,s-x0-2*lim+d[2]+d[3]);x1<=min(s-x0,lim-d[1]);x1++){
    int D1=d[1]+x1;if(D1<D0)continue;
    U a1=a0&K[b][D1][x1];if(!a1)continue;
    for(int x2=max(0,s-x0-x1-lim+d[3]);x2<=min(s-x0-x1,lim-d[2]);x2++){
     int x3=s-x0-x1-x2,D2=d[2]+x2,D3=d[3]+x3;
     if(D1>D2||D2>D3)continue;
     U a2=a1&K[b][D2][x2]&K[b][D3][x3];
     if(!a2)continue;
     M x=mat;D ds{D0,D1,D2,D3},xs{x0,x1,x2,x3};
     for(int i=0;i<4;i++)x[i][i]+=840*(ds[i]-9)+105*xs[i];
     int p=modes(x);U wanted=a2&q.want[p];
     if(!wanted)continue;
     for(int i=0;i<4;i++)cnt[1<<i]=xs[i];
     for(int k=0;k<64;k++)if((wanted>>k)&1){
      if(!extra(ds,b,k))continue;
      assert(p==inertia(x,4));
      U bit=1ull<<k;
      q.ok[p]|=bit;q.want[p]^=bit;
      q.all=0;for(auto u:q.want)q.all|=u;
      if(!q.all){--active;goto nextb;}
     }
    }
   }
  }
 nextb:;
 }
}
void walk(int i,int delta,int used,D d,M m){
 if(!active)return;
 if(!delta){leaves(used,d,m);return;}
 if(i==(int)masks.size())return;
 int t=masks[i],j=pc(t),c=delta/(j-1),u=840/(9-j);
 for(int k=0;k<4;k++)if(t&(1<<k))c=min(c,17-d[k]);
 for(int z=0;z<=c;z++){
  cnt[t]=z;walk(i+1,delta-z*(j-1),used+z,d,m);
  for(int k=0;k<4;k++)if(t&(1<<k)){
   ++d[k];for(int h=0;h<4;h++)if(t&(1<<h))m[k][h]+=u;
  }
 }
 cnt[t]=0;
}
int main(int argc,char**argv){
 assert(argc==2);DEL=stoi(argv[1]);
 int b,p,k;
 vector<array<int,3>> input;
 while(cin>>b>>p>>k){
  assert(MINB<=b&&b<=MAXB&&0<=p&&p<=4&&0<=k&&k<=63);
  Q[b].want[p]|=U(1)<<k;Q[b].all|=U(1)<<k;input.push_back({b,p,k});
 }
 for(int b=MINB;b<=MAXB;b++)if(Q[b].all){
  ++active;
  for(int d=0;d<=17;d++)for(int n=0;n<=d;n++)degree_allowed[b][d]|=K[b][d][n]=kset(d,n,b);
 }
 walk(0,DEL,0,D{},M{});
 for(auto x:input)cout<<x[0]<<' '<<x[1]<<' '<<x[2]<<' '<<((Q[x[0]].ok[x[1]]>>x[2])&1)<<'\n';


}
