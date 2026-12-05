// Independent spectral candidate enumeration: use degree population as
// independent variable and recover multiplicities from trace interpolation.
#include <bits/stdc++.h>
using namespace std;
using I=long long;
int sg(__int128 x){return (x>0)-(x<0);}
int surd(I x,I y,I d){
 if(!x)return sg(y);
 if(!y || sg(x)==sg(y))return sg(x);
 return sg((__int128)x*x-(__int128)y*y*d)*sg(x);
}
bool square(I d){I x=sqrtl(d);return x*x==d||(x+1)*(x+1)==d;}
bool local(I n,I lo,I hi,I many,I s,I p,I q){
 if(q%n)return false;
 I closed3=0;
 for(int i=0;i<2;i++){
   I d=i?hi:lo,count=i?many:n-many;
   I M=s*(d*d+d)-p*d+q-q/n;
   I cross=M-d*(d+1)*(d+1);
   if(cross<0||cross>d*(n-1-d))return false;
   closed3+=count*(d*d*(d+3)-M);
   bool ok=false;
   for(I h=max(0LL,d-(n-many)+(i==0));h<=min(d,many-(i!=0));h++){
    I twice=d*d*d+2*d*d+d*lo+(hi-lo)*h-M;
    if(0<=twice&&twice<=d*(d-1)&&twice%2==0){ok=true;break;}
   }
   if(!ok)return false;
 }
 return closed3>=0&&closed3%6==0;
}
int main(int argc,char**argv){
 for(I n=atoi(argv[1]);n<=atoi(argv[2]);n++){
  I size=0,N=n-1;
  for(I lo=3;lo<n-1;lo++)for(I hi=lo+1;hi<n-1;hi++){
   I de=hi-lo,S=lo+hi+1,v=2*n-de;
   if(v*v<=3*n*n)continue;
   for(I a=1;2*a+1<lo;a++)for(I b=a+1;a+b<lo;b++){
    I c=S-a-b,P=a*b+b*c+c*a,Q=a*b*c;
    if(c>=n||Q%n)continue;
    bool ok=true;
    for(I d:{lo,hi}){
      auto num=[&](I x,I y){return n*(d*d+d-(x+y)*d)+(n-1)*x*y;};
      if(num(b,c)<0||num(a,c)>0||num(a,b)<0){ok=false;break;}
    }
    if(!ok)continue;
    I d1=(a-b)*(a-c), d2=(b-a)*(b-c);
    for(I many=1;many<n;many++){
     I T=lo*n+many*de;if(T%2)continue;
     I T2=lo*(lo+1)*(n-many)+hi*(hi+1)*many;
     I r=T2-(b+c)*T+b*c*N, s=T2-(a+c)*T+a*c*N;
     if(r%d1||s%d2)continue;
     r/=d1;s/=d2;I t=N-r-s;
     if(min({r,s,t})<1||t*(lo+1)*(hi+1)<(n-many)*(hi+1)+many*(lo+1))continue;
     if(!local(n,lo,hi,many,S,P,Q))continue;
     cout<<"survivor "<<n<<' '<<lo<<' '<<hi<<" integer ("<<a<<", "<<b<<", "<<c<<") ("<<r<<", "<<s<<", "<<t<<") "<<many<<'\n';++size;
    }
   }
   for(I j=1;j<n;j++)for(I many=1;many<n;many++){
     I T=lo*n+many*de,A=S-j;if(T%2||A<3)continue;
     I num=T-N*j,den=A-2*j;
     if((den && num%den)||(!den&&num))continue;
     for(I r=(den?num/den:1),end=(den?r:(N-1)/2);r<=end;r++){
      I u=N-2*r;if(r<=0||u<=0)continue;
      I T2=lo*(lo+1)*(n-many)+hi*(hi+1)*many;
      I p=r*A*A+u*j*j-T2;
      if(p<=0||p%(2*r))continue;p/=2*r;
      I D=A*A-4*p;
      if(D<=0||square(D)||j*p%n)continue;
      auto cmp=[&](I sign,I y){return surd(A-2*y,sign,D);};
      if(cmp(-1,0)<=0||cmp(1,n)>=0)continue;
      int lo_j=cmp(-1,j),hi_j=cmp(1,j);
      I mt=hi_j<0?u:r;
      if(hi_j<0){
       if(A>=lo||j<=hi+1)continue;
      }else{
       if(surd(A+2*j-2*lo,-1,D)>=0||cmp(1,hi+1)<=0)continue;
      }
      if(mt*(lo+1)*(hi+1)<(n-many)*(hi+1)+many*(lo+1))continue;
      bool good=true;
      for(I d:{lo,hi}){
       I J=n*(d*d+d-A*d)+(n-1)*p;
       I X=n*(d*d+d-j*d),Y=(n-1)*j-n*d;
       if(sg(J)*lo_j*hi_j<0||surd(2*X+A*Y,Y,D)*lo_j<0||surd(2*X+A*Y,-Y,D)*hi_j<0){good=false;break;}
      }
      if(good&&local(n,lo,hi,many,S,j*A+p,j*p)){
       cout<<"survivor "<<n<<' '<<lo<<' '<<hi<<" quadratic ("<<j<<", "<<A<<", "<<p<<") ("<<u<<", "<<r<<", "<<r<<") "<<many<<'\n';++size;
      }
     }
   }
  }
  cout<<"order "<<n<<" necessary-spectra survivors "<<size<<'\n'<<flush;
 }
}
