#include <algorithm>
#include <array>
#include <iostream>
using namespace std;
using Z=long long;
int congruence(Z A,Z B,Z C,Z u,Z v,Z w){
  if (!A && B) { swap(A,B); swap(v,w); }
  if (!A && C) { swap(A,C); swap(u,w); }
  if (!A) return (u||v||w) ? 1+(-u*v*w>0) : 0;
  Z sign=A>0?1:-1;
  Z D=(A*B-u*u)*sign, E=(A*C-v*v)*sign, F=(A*w-u*v)*sign;
  Z det=D*E-F*F;
  return (A>0)+(det<0?1:(D+E>0?1+(det>0):0));
}
int main(){
  bool wanted[65][70]={};
  unsigned feasible[65][70]={};
  int b,N; while(cin>>b>>N){if(b<1||b>64||N<1||N>69)return 1; wanted[b][N]=true;}
  for(int g=0;g<=17;++g)for(int d=0;d+g<=17;++d)
  for(int e=0;e+d+g<=17;++e)
  for(int f=0;f+std::max(d,e)+g<=17;++f){
    // d,e,f are masks 12,13,23; g is mask 123.
    if(g==0 && ((d>0)+(e>0)+(f>0)<2)) continue;
    int x=d+e+g,y=d+f+g,z=e+f+g;
    int M=d+e+f+g, E=x+y+z;
    Z u=24*d+28*g,v=24*e+28*g,w=24*f+28*g;
    for(b=17;b<=61;++b){N=b+E-M;if(N>69)continue;
      if(!wanted[b][N] || N-E!=b-M) continue;
      int S=b-M, cap=min(17,b);
      for(int a1=max(0,S-(cap-y)-(cap-z));a1<=min(S,cap-x);++a1)
      for(int a2=max(0,S-a1-(cap-z));a2<=min(S-a1,cap-y);++a2){
        int a3=S-a1-a2;
        if(a1+x>a2+y||a2+y>a3+z) continue;
        Z A=168*(a1+x-9)+21*a1+24*(d+e)+28*g;
        Z B=168*(a2+y-9)+21*a2+24*(d+f)+28*g;
        Z C=168*(a3+z-9)+21*a3+24*(e+f)+28*g;
        array<Z,4> co={1,-(A+B+C), A*B+A*C+B*C-u*u-v*v-w*w,
                      -(A*B*C+2*u*v*w-A*w*w-B*v*v-C*u*u)};
        int last=1,p=0;for(auto h:co)if(h){int s=h>0?1:-1;p+=s!=last;last=s;}
        if(p!=congruence(A,B,C,u,v,w)) return 2;
        int kind=0, cut=b>=23?14:15;
        bool compatible=true;
        for(int deg:{a1+x,a2+y,a3+z}) if(deg>=cut){
          if(kind&&kind!=deg-13)compatible=false;
          kind=deg-13;
        }
        if(!compatible)continue;
        feasible[b][N]|=1u<<(p+4*kind);
      }
    }
  }
  for(b=1;b<=64;++b)for(N=1;N<=69;++N)if(wanted[b][N])
    cout<<b<<' '<<N<<' '<<feasible[b][N]<<'\n';
}
