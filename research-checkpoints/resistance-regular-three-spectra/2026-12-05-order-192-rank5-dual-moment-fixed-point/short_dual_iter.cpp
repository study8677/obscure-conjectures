// Exact filter: compatible discriminant classes, then capped moments.
#include <bits/stdc++.h>
using namespace std;using I=long long;using W=array<I,5>;using M=array<W,5>;using Mask=uint64_t;
struct Parser{const char*p,*e;Parser(const string&s):p(s.data()),e(p+s.size()){}I get(){while(p<e&&*p==' ')++p;bool neg=p<e&&*p=='-';if(neg)++p;if(p>=e||*p<'0'||*p>'9')throw runtime_error("input");I r=0;while(p<e&&*p>='0'&&*p<='9')r=10*r+(*p++-'0');return neg?-r:r;}};
I det(M a,int n){if(!n)return 1;if(n==1)return a[0][0];I r=0;for(int j=0;j<n;j++){M t{};for(int i=1;i<n;i++)for(int k=0,p=0;k<n;k++)if(k!=j)t[i-1][p++]=a[i][k];r+=(j%2?-1:1)*a[0][j]*det(t,n-1);}return r;}
M adj(M a,int n){M Q{};for(int i=0;i<n;i++)for(int j=0;j<n;j++){M t{};for(int h=0,u=0;h<n;h++)if(h!=j){for(int k=0,v=0;k<n;k++)if(k!=i)t[u][v++]=a[h][k];u++;}Q[i][j]=((i+j)%2?-1:1)*det(t,n-1);}return Q;}
I dot(W a,W b){return inner_product(a.begin(),a.end(),b.begin(),I(0));}
I md(I x,I m){I t=x%m;return t<0?t+m:t;}
struct Solver{
 int r=5,cut=0,l=0,h=0;
 I D,NM,DM; M G{},A{};
 vector<W> V,Y,P; vector<int> C; vector<I> moments;
 map<W,int> exemplar;
 set<vector<W>> visit;
 I groups=0,maxgroups=0,keptgroups=0;
 bool hi(int j)const{return j<r?j>=cut:j>=r+l;}
 W add(W a,const W&b)const{for(int j=0;j<r;j++){a[j]+=b[j];if(a[j]>=D)a[j]-=D;}return a;}
 W residue(W a)const{for(int j=0;j<r;j++)a[j]=md(a[j],D);return a;}
 bool compatible(const vector<W>& group,const W&y)const{
  const W& v=V[exemplar.at(y)];
  for(auto &g:group)if(dot(g,v)%D)return false;
  return true;
 }
 vector<W> extend(const vector<W>&group,const W&y)const{
  vector<W> N=group;
  for(W a=y;!binary_search(group.begin(),group.end(),a);a=add(a,y)){
   for(auto &g:group)N.push_back(add(g,a));
   if((I)N.size()*N.size()>D)return {};
  }
  sort(N.begin(),N.end());
  if(adjacent_find(N.begin(),N.end())!=N.end())throw runtime_error("group duplicate");
  if(D%((I)N.size()*N.size()))return {};
  return N;
 }
 bool feasible_direction(const vector<int>&J,const W&p,I S0,int sg,int extreme_count)const{
  I num=240*S0;
  if(num%D)return false; // Tight-frame squared moment is an integer.
  I M=num/D;
  int total[5]={};
  if(sg==0){
   if(M>192||M%2)return false;
   total[1]=total[3]=M/2;total[2]=192-M;
  }else{
   // With one extreme sign, let a=#(+2), b=#(+1), c=#(-1).
   // 4a+b+c=M and 2a+b=c. Thus all five totals are determined by a.
   int a=extreme_count;
   if(M%2)return false;
   total[4]=a;total[3]=M/2-3*a;total[1]=M/2-a;total[2]=192-M+3*a;
   if(*min_element(total,total+5)<0)return false;
  }
  int L[5]={},H[5]={},ml[5]={},mh[5]={};
  for(int j:J){
   I val=dot(p,Y[j]);
   if(val%D)throw runtime_error("nonintegral");
   int t=val/D;
   if(sg==-1)t=-t;
   bool allowed=sg ? (-1<=t&&t<=2) : abs(t)<=1;
   if(!allowed){if(j<r)return false;continue;}
   if(hi(j)){H[t+2]+=C[j];mh[t+2]+=j<r;}
   else {L[t+2]+=C[j];ml[t+2]+=j<r;}
  }
  if(sg&&L[4]+ml[4]<1)return false;
  int min_low=0,max_low=0;
  for(int k=0;k<5;k++){
   int lo=max(ml[k],total[k]-mh[k]-H[k]),up=min(ml[k]+L[k],total[k]-mh[k]);
   if(sg&&k==4)lo=max(lo,1);
   if(lo>up)return false;
   min_low+=lo;max_low+=up;
  }
  return min_low<=84&&84<=max_low;
 }
 bool test(const vector<W>& group)const{
  vector<int> J;
  for(int j=0;j<(int)V.size();j++)if((j<r||C[j])&&binary_search(group.begin(),group.end(),residue(Y[j])))J.push_back(j);
  vector<int> dirs;
  for(int t=0;t<(int)P.size();t++){
   bool ok=true;
   for(const W&g:group)if(dot(P[t],g)%D){ok=false;break;}
   if(ok)dirs.push_back(t);
  }
  auto erase=[&](const W&p,int sign){
   vector<int>keep;
   for(int j:J){
    I v=dot(p,Y[j]);
    bool removed=sign? v==2*sign*D : abs(v)==2*D;
    if(removed&&j<r)return false;
    if(!removed)keep.push_back(j);
   }
   J.swap(keep);return true;
  };
  for(int t:dirs)if(moments[t]!=D&&!erase(P[t],0))return true;
  for(;;){
   size_t m=J.size();
   for(int t:dirs){
    const W&p=P[t];I q=moments[t];
    if(q!=D){
     if(!feasible_direction(J,p,q,0,0))return true;
    }else{
     bool plus=false,minus=false;
     for(int a=16;a<=40&&(!plus||!minus);a++){
      if(!plus)plus=feasible_direction(J,p,q,1,a);
      if(!minus)minus=feasible_direction(J,p,q,-1,a);
     }
     if(!plus&&!minus)return true;
     if(!plus&&!erase(p,1))return true;
     if(!minus&&!erase(p,-1))return true;
    }
   }
   if(m==J.size())break;
  }
  int lo=0,high=0;
  for(int j:J){if(hi(j))high+=C[j];else lo+=C[j];}
  return lo<84-cut||high<108-(r-cut);
 }
 bool go(vector<W> H){
  if(!visit.insert(H).second)return true;
  groups++;
  bool grew=false;
  for(auto& [g,i]:exemplar){
   if(binary_search(H.begin(),H.end(),g)||!compatible(H,g))continue;
   auto K=extend(H,g);
   if(K.empty())continue;
   grew=true;
   if(!go(std::move(K)))return false;
  }
  if(grew)return true;
  maxgroups++;
  if(test(H))return true;
  keptgroups++;
  return false;
 }
 bool run(const string& line,I nm,I dm){
  NM=nm;DM=dm;Parser f(line);
  for(int i=0;i<r;i++)for(int j=0;j<r;j++)G[i][j]=f.get();
  D=f.get();cut=f.get();l=f.get();h=f.get();
  if(D<=0||D!=det(G,r)||D>32768||cut<0||cut>5||l<0||h<0)throw runtime_error("gram row");
  V.resize(r+l+h);Y.resize(r+l+h);C.resize(r+l+h);
  for(int j=0;j<r;j++)V[j]=G[j];
  for(int j=r;j<(int)V.size();j++)for(int u=0;u<r;u++)V[j][u]=f.get();
  A=adj(G,r);
  for(int j=0;j<(int)V.size();j++){
   I q=hi(j)?8:4,c=240*q;
   for(int t=0;t<r;t++){
    Y[j][t]=dot(A[t],V[j]);
    c-=V[j][t]*V[j][t];
   }
   if(dot(Y[j],V[j])!=q*D)throw runtime_error("norm");
   if(c<0)return true; // The mandatory basis already spends excess frame energy.
   C[j]=c/(q*q);
   if(j<r||C[j])exemplar.emplace(residue(Y[j]),j);
  }
  W bound{},p{};
  for(int j=0;j<r;j++){
   while(DM*(bound[j]+1)*(bound[j]+1)<NM*G[j][j])bound[j]++;
  }
  function<void(int,int)> gen=[&](int j,int sign){
   if(j==r){
    if(!sign)return;
    W v{};for(int k=0;k<r;k++)v[k]=dot(A[k],p);
    I q=dot(v,p);if(DM*q<NM*D){P.push_back(p);moments.push_back(q);}
    return;
   }
   for(I v=(sign?-bound[j]:0);v<=bound[j];v++){
    p[j]=v;gen(j+1,sign||v);
   }
  };
  gen(0,0);
  return go(vector<W>{W{}});
 }
};
int main(int ac,char**av){
 if(ac!=3&&ac!=4)return 2;
 bool keep_only=ac==4&&string(av[3])=="keep";
 if(ac==4&&!keep_only)return 2;
 I nm=atoll(av[1]),dm=atoll(av[2]);
 if(nm<=0||dm<=0||60*nm>61*dm)return 2;
 string line;I n=0,nclosed=0,g=0;
 while(getline(cin,line)){
  Solver s;bool pass=s.run(line,nm,dm);
  nclosed+=pass;g+=s.groups;
  if(keep_only){if(!pass)cout<<n<<'\t'<<line<<'\n';}
  else cout<<n<<" "<<(pass?"CLOSED":"KEEP")<<"\n";
  n++;
 }
 cerr<<n<<" rows, "<<nclosed<<" closed, "<<g<<" groups\n";
}
