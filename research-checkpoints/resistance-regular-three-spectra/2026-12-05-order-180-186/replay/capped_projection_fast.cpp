// Same certificate format as capped_projection.cpp. Greedy convex maxima on
// an integer histogram are exactly the sorted-score bounds, without sorting
// a large vector pool for every direction.
#include <bits/stdc++.h>
using namespace std;using I=long long;using V=array<int,5>;
struct Parser{
 const char*p,*end;
 Parser(const string&s):p(s.data()),end(p+s.size()){}
 I get(){
  while(p!=end && (*p==' '||*p=='\t'))++p;
  if(p==end)throw runtime_error("short row");
  bool neg=*p=='-';if(neg)++p;
  I v=0;
  if(p==end || *p<'0'||*p>'9')throw runtime_error("bad token");
  while(p!=end && *p>='0'&&*p<='9')v=v*10+(*p++-'0');
  return neg?-v:v;
 }
};
int ip(const V&a,const V&b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]+a[3]*b[3]+a[4]*b[4];}
constexpr int M=512;
I bound(const int* h,int a,int b,int n,int s){
 I ans=0;
 while(n){
  if(a>b)throw runtime_error("capacity shortfall");
  for(;a<=b&&!h[a+M];a++){}
  for(;a<=b&&!h[b+M];b--){}
  if(a>b)throw runtime_error("capacity shortfall");
  int aa=a*(a-s),bb=b*(b-s),x;
  if(aa>=bb)x=a++;else x=b--;
  int k=min(n,h[x+M]);ans+=(I) x*(x-s)*k;n-=k;
 }
 return ans;
}
int main(int argc,char**argv){
 if(argc!=9)return 1;
 int r=atoi(argv[1]),lo=atoi(argv[2]),hi=atoi(argv[3]),ql=atoi(argv[4]),qh=atoi(argv[5]),S=atoi(argv[6]),mh=atoi(argv[7]);
 ifstream in(argv[8]);string line;I row=0,keep=0;
 vector<V>P;int n3=1;for(int i=0;i<r;i++)n3*=3;
 for(int i=1;i<n3;i++){
  int j=i,f=0;V p{};
  for(int k=0;k<r;k++){p[k]=j%3==2?-1:j%3;j/=3;if(!f)f=p[k];}
  if(f==1)P.push_back(p);
 }
 stable_sort(P.begin(),P.end(),[](const V&a,const V&b){return count(a.begin(),a.end(),0)>count(b.begin(),b.end(),0);});
 while(getline(in,line)){
  Parser f(line);vector<V>v(r);
  for(int i=0;i<r;i++)for(int j=0;j<r;j++)v[i][j]=f.get();
  I D=f.get();int cut=f.get(),l=f.get(),h=f.get();
  for(int j=0;j<l+h;j++){V a{};for(int k=0;k<r;k++)a[k]=f.get();v.push_back(a);}
  auto H=[&](int j){return j<r?j>=cut:j>=r+l;};
  int N[2]={lo-cut,hi-(r-cut)*mh},sum[2]={0,0};
  vector<int>c(v.size());bool bad=false;
  for(int j=0;j<(int)v.size();j++){
   int t=H(j),q=t?qh:ql,e=S*q;
   for(int i=0;i<r;i++)e-=(i<cut?1:mh)*v[j][i]*v[j][i];
   if(e<0){cout<<row<<" NEG "<<j<<'\n';bad=true;break;}
   c[j]=e/(q*q);sum[t]+=c[j];
  }
  if(bad){row++;continue;}
  if(sum[0]<N[0]||sum[1]<N[1]){cout<<row<<" CAP\n";row++;continue;}
  for(auto p:P){
   I m1=0,m2=0;int a[2]={INT_MAX,INT_MAX},b[2]={INT_MIN,INT_MIN};
   int hist[2][2*M+1]={};
   for(int j=0;j<(int)v.size();j++){
    if(j>=r&&!c[j])continue;
    int x=ip(v[j],p);
    if(j<r){int m=j<cut?1:mh;m1-=m*x;m2+=(I)S*p[j]*x-(I)m*x*x;}
    if(c[j]){
     if(abs(x)>M)return 3;
     int t=H(j);hist[t][x+M]+=c[j];a[t]=min(a[t],x);b[t]=max(b[t],x);
    }
   }
   for(int t=0;t<2;t++)if(!N[t])a[t]=b[t]=0;
   int why=10000;I U=(I)N[0]*b[0]+(I)N[1]*b[1],L=(I)N[0]*a[0]+(I)N[1]*a[1];
   if(m1<L)why=-100;
   if(m1>U)why=-101;
   for(int k=0;k<2&&why==10000;k++){
    int s=a[k]+b[k];
    if(s==-100||s==-101)continue; // keep old replay format unambiguous
    I up=bound(hist[0],a[0],b[0],N[0],s)+bound(hist[1],a[1],b[1],N[1],s);
    if(m2-s*m1>up)why=s;
   }
   if(why!=10000){cout<<row<<" D "<<why;for(int j=0;j<r;j++)cout<<' '<<p[j];cout<<'\n';bad=true;break;}
  }
  if(!bad){cout<<row<<" KEEP\n";keep++;}
  row++;
 }
 cerr<<"exact capped projection processed "<<row<<" retained "<<keep<<'\n';
}
