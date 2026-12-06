#include <cassert>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <fstream>
#include <map>
#include <tuple>
#include <vector>
#include <array>
using U=uint32_t;
using namespace std;
int pc(U x){return __builtin_popcount(x);}
int ix(U x){return __builtin_ctz(x);}
int main(int argc,char**argv){
 int degree=atoi(argv[1]),edge=atoi(argv[2]),nonedge=atoi(argv[3]);
 ifstream d("lowdata.txt"),ins("minuscule-masks.txt"); int n,l; d>>n;
 assert(n==27); U adj[27];for(auto &x:adj)d>>x;d>>l;
 vector<tuple<U,U,int>> lows;
 for(int j=0;j<l;++j){U no,yes;int cap;d>>no>>yes>>cap;lows.emplace_back(no,yes,cap);}
 U M;map<int,array<int,3>> count;
 while(ins>>hex>>M){auto &z=count[pc(M)];++z[0];int c[27]{},common[27][27]{},k[27];
  for(auto [bad,yes,cap]:lows){
   if(bad&M)continue;yes&=M;
   for(U p=yes;p;p&=p-1){int i=ix(p);c[i]+=cap;for(U q=p&(p-1);q;q&=q-1)common[i][ix(q)]+=cap;}
  }
  bool fail=false;
  for(U p=M;p;p&=p-1){int i=ix(p);k[i]=degree-pc(adj[i]&M);if(c[i]<k[i]){fail=true;break;}}
  if(fail){++z[1];continue;}
  for(U p=M;p&&!fail;p&=p-1){int i=ix(p);for(U q=p&(p-1);q;q&=q-1){int j=ix(q);
     int bound=max(k[i]-c[i]+common[i][j],k[j]-c[j]+common[i][j]);
     if(bound+pc(M&adj[i]&adj[j])>((adj[i]>>j&1)?edge:nonedge)){fail=true;break;}
  }}
  if(fail)++z[2];
  else if(argc>4)cout<<hex<<M<<"\n";
 }
 for(auto [s,z]:count)cerr<<s<<" "<<z[0]<<" "<<z[1]<<" "<<z[2]<<" "<<z[0]-z[1]-z[2]<<"\n";
}
