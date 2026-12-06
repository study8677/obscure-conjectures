#include <bits/stdc++.h>
using namespace std;
using I=long long;
using R=array<I,4>;
I dot(const R& a,const R& b){return inner_product(a.begin(),a.end(),b.begin(),0LL);}
I lower(const vector<I>& v,I n,I S){
 if(n==0)return 0;
 auto j=lower_bound(v.begin(),v.end(),S,[&](I z,I t){return n*z<t;});
 if(j==v.end())abort();
 if(n*(*j)==S)return (*j)*S;
 if(j==v.begin())abort();
 I U=*j,L=*(j-1);
 return (L+U)*S-n*L*U;
}
bool rejects(const array<R,4>& A,const vector<R> W[2],int cut,I nl,I nh,I D){
 for(I a=-1;a<=1;a++)for(I b=-1;b<=1;b++)for(I c=-1;c<=1;c++)for(I d=-1;d<=1;d++){
  R k{a,b,c,d};
  auto j=find_if(k.begin(),k.end(),[](I t){return t!=0;});
  if(j==k.end()||*j<0)continue;
  R dotA{};
  for(int i=0;i<4;i++)dotA[i]=dot(A[i],k);
  I tar=-accumulate(dotA.begin(),dotA.end(),0LL), Q=D*dot(dotA,k)-dot(dotA,dotA);
  vector<I> Y[2];
  for(int t:{0,1}){
   for(auto& x:W[t])Y[t].push_back(dot(x,k));
   for(int i=0;i<4;i++)if((i>=cut)==t)Y[t].push_back(dotA[i]);
   sort(Y[t].begin(),Y[t].end());
   Y[t].erase(unique(Y[t].begin(),Y[t].end()),Y[t].end());
  }
  const I n=nl-cut,m=nh-(4-cut);
  if(Y[0].empty()||Y[1].empty())return true;
  const I l=Y[0].front(),u=Y[0].back(),p=Y[1].front(),q=Y[1].back();
  I z0=max(n*l,tar-m*q),z1=min(n*u,tar-m*p);
  if(z0>z1)return true;
  I slope=l+u-p-q;
  I maximum=slope*(slope>=0?z1:z0)+(p+q)*tar-n*l*u-m*p*q;
  if(maximum<Q)return true;
  auto test=[&](I z){return lower(Y[0],n,z)+lower(Y[1],m,tar-z);};
  I minimum=min(test(z0),test(z1));
  for(I f:Y[0])if(n*f>z0&&n*f<z1)minimum=min(minimum,test(n*f));
  for(I f:Y[1])if(tar-m*f>z0&&tar-m*f<z1)minimum=min(minimum,test(tar-m*f));
  if(minimum>Q)return true;
 }
 return false;
}
int main(int argc,char**argv){
 if(argc!=4)return 1;
 I L=atoll(argv[1]), H=atoll(argv[2]), D=atoll(argv[3]);
 string ln;I closed=0,open=0;
 while(getline(cin,ln)){
  istringstream in(ln);
  array<R,4>A{};
  for(auto& r:A)for(I& x:r)if(!(in>>x))return 2;
  I D0,k,m,n;if(!(in>>D0>>k>>m>>n))return 3;
  vector<R> W[2];
  for(int t:{0,1})for(I j=0;j<(t?n:m);j++){
   R w;for(I& x:w)if(!(in>>x))return 4;
   W[t].push_back(w);
  }
  I junk;if(in>>junk)return 5;
  if(rejects(A,W,k,L,H,D))closed++;
  else{open++;cout<<ln<<'\n';}
 }
 cerr<<closed<<" bases excluded by directional moments, "<<open<<" remain\n";
 return 0;
}
