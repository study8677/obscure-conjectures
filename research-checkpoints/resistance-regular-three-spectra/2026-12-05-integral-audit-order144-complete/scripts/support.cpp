// Exact filter: compatible discriminant classes, then population caps.
#include <bits/stdc++.h>
using namespace std;using I=long long;using W=array<I,5>;using M=array<W,5>;using Mask=uint64_t;
struct Parser{const char*p,*e;Parser(const string&s):p(s.data()),e(p+s.size()){}I get(){while(p<e&&*p==' ')++p;bool neg=p<e&&*p=='-';if(neg)++p;if(p>=e||*p<'0'||*p>'9')throw runtime_error("input");I r=0;while(p<e&&*p>='0'&&*p<='9')r=10*r+(*p++-'0');return neg?-r:r;}};
I det(M a,int n){if(!n)return 1;if(n==1)return a[0][0];I r=0;for(int j=0;j<n;j++){M t{};for(int i=1;i<n;i++)for(int k=0,p=0;k<n;k++)if(k!=j)t[i-1][p++]=a[i][k];r+=(j%2?-1:1)*a[0][j]*det(t,n-1);}return r;}
M adj(M a,int n){M Q{};for(int i=0;i<n;i++)for(int j=0;j<n;j++){M t{};for(int h=0,u=0;h<n;h++)if(h!=j){for(int k=0,v=0;k<n;k++)if(k!=i)t[u][v++]=a[h][k];u++;}Q[i][j]=((i+j)%2?-1:1)*det(t,n-1);}return Q;}
I dot(W a,W b){return inner_product(a.begin(),a.end(),b.begin(),I(0));}
I md(I x,I m){I t=x%m;return t<0?t+m:t;}
using Hist=array<int,17>; // indices for products from -3 through 13
I greedy(const Hist& h,int n,int power,int slope,int sign){
 vector<pair<I,int>> v;
 for(int z=-3;z<=13;z++)if(h[z+3]){
  I x=power==1?z:z*(z-slope);v.push_back({sign*x,h[z+3]});
 }
 sort(v.begin(),v.end());
 I out=0;for(auto[x,c]:v){int k=min(n,c);out+=x*k;n-=k;if(!n)break;}
 if(n)throw runtime_error("insufficient positive capacity");
 return out;
}
struct Screen{
 M G{},A{}; I D=0; int cut=0,l=0,h=0;
 vector<W> V,Y;
 vector<int> color,must,C;
 vector<bool> live;
 int norm(int j)const{return color[j]?13:9;}
 bool compatible(int t,int j,int& z)const{
  I a=dot(Y[t],V[j]);if(a%D)return false;
  z=a/D;return z>=-3&&z<=13&&z%2;
 }
 bool necessary(int t)const{
  Hist moments[2]{},neighbors[2]{};
  int cnt[2]={68-cut,76-5*(5-cut)};
  int ncap[2]={},nc[2]={};
  I m1=0,m2=320*norm(t);
  int ownExtra=must[t]?0:(color[t]?5:1);
  if(C[t]<ownExtra)return false;
  cnt[color[t]]-=ownExtra;
  m1-=ownExtra*norm(t);m2-=ownExtra*norm(t)*norm(t);
  for(int j=0;j<(int)V.size();j++)if(live[j]){
   int z;if(!compatible(t,j,z)){if(must[j])return false;continue;}
   m1-=(I)must[j]*z;m2-=(I)must[j]*z*z;
   int c=color[j],k=C[j]-(j==t?ownExtra:0);
   moments[c][z+3]+=k;ncap[c]+=k;
   int avail=C[j]+must[j]-(j==t);
   if(avail>0 && !(z==-3&&(color[t]||color[j]))){
    int d=15+color[t], f=15+c;
    int common=(z+3)/2+d+f-30;
    if(common>=0&&common<min(d,f)){neighbors[c][z+3]+=avail;nc[c]+=avail;}
   }
  }
  if(ncap[0]<cnt[0]||ncap[1]<cnt[1]||m2<0)return false;
  int d=15+color[t]; I obj=(d-2)*norm(t);bool neighbor=false;
  for(int cross=1;cross<=d;cross+=2){
   int k[2]={d-cross,d-cross};k[1-color[t]]=cross;
   if(nc[0]<k[0]||nc[1]<k[1])continue;
   I lb=greedy(neighbors[0],k[0],1,0,1)+greedy(neighbors[1],k[1],1,0,1);
   I ub=-greedy(neighbors[0],k[0],1,0,-1)-greedy(neighbors[1],k[1],1,0,-1);
   if(lb<=obj&&obj<=ub){neighbor=true;break;}
  }
  if(!neighbor)return false;
  for(int sign:{1,-1}){
   if(sign*m1<greedy(moments[0],cnt[0],1,0,sign)+greedy(moments[1],cnt[1],1,0,sign))return false;
   for(int slope=-6;slope<=26;slope+=2)
    if(sign*(m2-slope*m1)<greedy(moments[0],cnt[0],2,slope,sign)+greedy(moments[1],cnt[1],2,slope,sign))return false;
  }
  return true;
 }
 bool run(const string& line){
  Parser f(line);
  for(auto&g:G)for(auto&v:g)v=f.get();
  D=f.get();cut=f.get();l=f.get();h=f.get();
  if(D<=0||D!=det(G,5)||cut<0||cut>1||min(l,h)<0)throw runtime_error("input shape");
  A=adj(G,5);V.resize(5+l+h);Y.resize(V.size());
  color.resize(V.size());must.resize(V.size());C.resize(V.size());live.resize(V.size());
  for(int j=0;j<(int)V.size();j++){
   if(j<5)V[j]=G[j];else for(auto&x:V[j])x=f.get();
   color[j]=(j<5?j>=cut:j>=5+l);
   must[j]=j<5?(color[j]?5:1):0;
   int q=norm(j);I c=320*q;
   for(int i=0;i<5;i++){Y[j][i]=dot(A[i],V[j]);c-=(i<cut?1:5)*V[j][i]*V[j][i];}
   if(dot(Y[j],V[j])!=D*q)throw runtime_error("bad norm");
   if(c<0)return true;
   C[j]=c/(q*q);
   live[j]=must[j]||C[j]>=(color[j]?5:1);
  }
  bool changed=true;
  while(changed){
   changed=false;
   for(int j=0;j<(int)V.size();j++)if(live[j]&&!necessary(j)){
    if(must[j])return true;
    live[j]=false;changed=true;
   }
  }
  return false;
 }
};
int main(){
 string line;I i=0,closed=0;
 while(getline(cin,line)){
  Screen s;bool z=s.run(line);closed+=z;
  if(!z)cout<<i<<'\t'<<line<<'\n';
  i++;
 }
 cerr<<i<<" rows "<<closed<<" closed "<<i-closed<<" retained\n";
}
