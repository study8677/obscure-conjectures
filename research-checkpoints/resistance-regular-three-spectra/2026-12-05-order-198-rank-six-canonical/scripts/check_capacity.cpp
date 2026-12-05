// Witness-only integer checker. Reconstructs occupancy caps, sorts actual
// projected scores independently of the histogram cap finder, and checks
// complete row-number coverage including every residual.
#include <bits/stdc++.h>
using namespace std;using I=long long;using V=array<int,6>;
constexpr int R=6;
vector<int> nums(const string&s){
 vector<int>a;
 const char*p=s.data(),*e=p+s.size();
 while(p<e){
  while(p<e&&isspace((unsigned char)*p))++p;
  if(p==e)break;
  int sign=1;if(*p=='-'){sign=-1;++p;}
  I v=0;bool got=false;
  while(p<e&&'0'<=*p&&*p<='9'){v=v*10+(*p++-'0');got=true;}
  if(!got || v>INT_MAX)throw runtime_error("invalid integer");
  a.push_back(sign*v);
 }
 return a;
}
int dot(const V&a,const V&b,int r){int z=0;for(int j=0;j<r;j++)z+=a[j]*b[j];return z;}
void require(bool x){if(!x)throw runtime_error("invalid certificate");}
int main(int argc,char**argv){
 if(argc!=10)return 1;
 int r=atoi(argv[1]),L=atoi(argv[2]),H=atoi(argv[3]),ql=atoi(argv[4]),qh=atoi(argv[5]),S=atoi(argv[6]),mh=atoi(argv[7]);
 ifstream in(argv[8]),log(argv[9]);require(in.is_open()&&log.is_open());
 string line,ver;I index=0,kept=0;
 while(getline(in,line)){
  require(bool(getline(log,ver)));
  istringstream vs(ver);I got;string tag;vs>>got>>tag;
  require(got==index++);
  if(tag=="KEEP"){cout<<line<<'\n';++kept;continue;}
  auto a=nums(line);int cut=a.at(r*r+1),low=a.at(r*r+2),high=a.at(r*r+3);
  int j0=r*r+4; require((int)a.size()==j0+r*(low+high));
  vector<V> types;
  for(int j=0;j<r*r;j+=r){
   V v{};copy(a.begin()+j,a.begin()+j+r,v.begin());types.push_back(v);
  }
  for(int j=j0;j<(int)a.size();j+=r){
   V v{};copy(a.begin()+j,a.begin()+j+r,v.begin());types.push_back(v);
  }
  int n[2]={L-cut,H-mh*(r-cut)};
  auto group=[&](int j){return j<r?j>=cut:j>=r+low;};
  vector<int>raw;
  for(int k=0;k<(int)types.size();k++){
   int q=group(k)?qh:ql,z=q*S;
   for(int j=0;j<r;j++)z-=(j<cut?1:mh)*types[k][j]*types[k][j];
   raw.push_back(z);
  }
  if(tag=="NEG"){int c;vs>>c;require(raw.at(c)<0);continue;}
  vector<int>C;int sum[2]={0,0};
  for(int k=0;k<(int)raw.size();k++){
   require(raw[k]>=0);
   int q=group(k)?qh:ql;
   C.push_back(raw[k]/(q*q));sum[group(k)]+=C.back();
  }
  if(tag=="CAP"){require(sum[0]<n[0]||sum[1]<n[1]);continue;}
  require(tag=="D" && sum[0]>=n[0] && sum[1]>=n[1]);
  int s;V p{};vs>>s;for(int j=0;j<r;j++)vs>>p[j];
  require(bool(vs));
  I mean=0,sq=0;
  vector<pair<int,int>>list[2];
  for(int i=0;i<(int)types.size();i++){
   int z=dot(types[i],p,r);
   if(i<r){int m=i<cut?1:mh;mean-=(I)m*z;sq+=(I)S*p[i]*z-(I)m*z*z;}
   if(C[i])list[group(i)].push_back({z,C[i]});
  }
  if(s==-100||s==-101){
   I bound=0;
   for(int t=0;t<2;t++)if(n[t]){
    require(!list[t].empty());
    bound+=(I)n[t]*(s==-100?min_element(list[t].begin(),list[t].end())->first:
                              max_element(list[t].begin(),list[t].end())->first);
   }
   require(s==-100?mean<bound:mean>bound);
   continue;
  }
  I b=0;
  for(int t=0;t<2;t++){
   vector<pair<I,int>> ranked;for(auto[z,c]:list[t])ranked.push_back({(I)z*(z-s),c});
   sort(ranked.begin(),ranked.end(),greater<>());
   int left=n[t];
   for(auto[x,c]:ranked){int k=min(c,left);b+=x*k;left-=k;if(!left)break;}
   require(left==0);
  }
  require(sq-(I)s*mean>b);
 }
 require(!getline(log,ver));cerr<<index<<" checked, "<<kept<<" kept\n";
}
