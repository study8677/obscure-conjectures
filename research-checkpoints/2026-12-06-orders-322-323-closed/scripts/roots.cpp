#include <bits/stdc++.h>
using namespace std;
using I=long long;
using Z=__int128;
int sgn(Z v){return (v>0)-(v<0);}
int radical(I a,I b,I d){
 if(!b)return sgn(a); if(!a || sgn(a)==sgn(b))return sgn(b);
 return sgn((Z)a*a-(Z)b*b*d)*sgn(a);
}
I isq(I n){I r=sqrtl(n);while((r+1)*(r+1)<=n)++r;while(r*r>n)--r;return r;}
bool cubic(I n,I l,I h,I H,I S,I P,I Q){
 if(Q%n)return false;
 auto m=[&](I d){return S*(d*d+d)-P*d+Q-Q/n;};
 for(I d:{l,h}){
  I b=m(d)-d*(d+1)*(d+1);
  if(b<0||b>d*(n-d-1))return false;
  I lo=max(0LL,d-(n-H)+(d==l)),hi=min(d,H-(d==h));
  bool ok=false;
  for(I j=lo;j<=hi;j++){
   I u=d*(l-1)+j*(h-l)-b;
   if(u>=0&&u<=d*(d-1)&&u%2==0){ok=true;break;}
  }
  if(!ok)return false;
 }
 I total=(n-H)*(l*l*(l+3)-m(l))+H*(h*h*(h+3)-m(h));
 return total>=0&&total%6==0;
}
bool check_H(I n,I l,I h,I trace,I mult,I& H){
 if(trace%2||(trace-n*l)%(h-l))return false;
 H=(trace-n*l)/(h-l);
 return 0<H&&H<n&&mult*(l+1)*(h+1)>=(n-H)*(h+1)+H*(l+1);
}
int main(int argc,char**argv){
 int n0=argc>1?atoi(argv[1]):13,n1=argc>2?atoi(argv[2]):150;
 for(I n=n0;n<=n1;n++){
  I out=0;
  for(I l=3;l<n-2;l++)for(I h=l+1;h<n-1;h++){
   if((2*n-h+l)*(2*n-h+l)<=3*n*n)continue;
   I S=l+h+1,N=n-1;
   for(I a=1;2*a+1<l;a++)for(I b=a+1;a+b<l;b++){
    I c=S-a-b;
    if(c>=n)continue;
    I W=a*(S-a),X=b*(S-b),Y=c*(S-c);
    if(a*b*c%n)continue;
    bool local=true;
    for(I d:{l,h}){
     auto M=[&](I x,I y){return n*(d*d+d-(x+y)*d)+(n-1)*x*y;};
     if(M(b,c)<0||M(a,c)>0||M(a,b)<0){local=false;break;}
    }
    if(!local)continue;
    for(I r=1;r<N-1;r++){
     I v=n*l*h-r*W-(N-r)*Y;
     if(v%(X-Y))continue;
     I s=v/(X-Y),t=N-r-s,H;
     if(s<=0||t<=0||!check_H(n,l,h,r*a+s*b+t*c,t,H))continue;
     if(!cubic(n,l,h,H,S,a*b+a*c+b*c,a*b*c))continue;
     cout<<"survivor "<<n<<' '<<l<<' '<<h<<" integer ("<<a<<", "<<b<<", "<<c<<") ("<<r<<", "<<s<<", "<<t<<") "<<H<<'\n';
     ++out;
    }
   }
   for(I j=1;j<n;j++){
    I A=S-j;
    if(A<3)continue;
    for(I r=1;2*r<N;r++){
     I u=N-2*r,w=n*l*h-(r+u)*j*A;
     if(w%(2*r))continue;
     I P=w/(2*r),D=A*A-4*P;
     if(P<=0||D<=0||(j*P)%n||isq(D)*isq(D)==D)continue;
     auto cmp=[&](int sign,I k){return radical(A-2*k,sign,D);};
     if(cmp(-1,0)<=0||cmp(1,n)>=0)continue;
     int ja=cmp(-1,j),jb=cmp(1,j);
     I top=0;
     if(ja>0){
      if(radical(A+2*j-2*l,-1,D)>=0||cmp(1,h+1)<=0)continue;
      top=r;
     }else if(jb<0){
      if(A>=l||j<=h+1)continue;
      top=u;
     }else{
      if(radical(A+2*j-2*l,-1,D)>=0||cmp(1,h+1)<=0)continue;
      top=r;
     }
     I H;
     if(!check_H(n,l,h,u*j+r*A,top,H))continue;
     bool ok=true;
     for(I d:{l,h}){
      I X=n*(d*d+d-j*d),Y=(n-1)*j-n*d;
      I NJ=n*(d*d+d-A*d)+(n-1)*P;
      if(sgn(NJ)*ja*jb<0||radical(2*X+A*Y,Y,D)*ja<0||radical(2*X+A*Y,-Y,D)*jb<0){ok=false;break;}
     }
     if(ok&&cubic(n,l,h,H,S,j*A+P,j*P)){
      cout<<"survivor "<<n<<' '<<l<<' '<<h<<" quadratic ("<<j<<", "<<A<<", "<<P<<") ("<<u<<", "<<r<<", "<<r<<") "<<H<<'\n';++out;
     }
    }
   }
  }
  cout<<"order "<<n<<" necessary-spectra survivors "<<out<<'\n'<<flush;
 }
}
