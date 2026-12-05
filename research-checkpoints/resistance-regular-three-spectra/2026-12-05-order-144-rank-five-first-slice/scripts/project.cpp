#include <bits/stdc++.h>
using namespace std;
using I=long long;
using W=array<I,5>;
I ip(const W&a,const W&b){return inner_product(a.begin(),a.end(),b.begin(),0LL);}
int main(){
 vector<W> P; W p{};
 auto go=[&](auto&& go,int j,bool used)->void{
   if(j==5){if(used)P.push_back(p);return;}
   for(I v=used?-1:0;v<=1;v++){p[j]=v;go(go,j+1,used||v);}
 };
 go(go,0,false);
 stable_sort(P.begin(),P.end(),[](W const&a,W const&b){return ip(a,a)<ip(b,b);});
 string line; I i=0,closed=0;
 while(getline(cin,line)){
   istringstream in(line);array<W,5> G{};
   for(auto&r:G)for(auto&v:r)in>>v;
   I D,cut,l,h;in>>D>>cut>>l>>h;
   if(!in||D<=0||cut<0||cut>1||l<0||h<0)return 2;
   vector<W> V(l+h);for(auto&r:V)for(auto&v:r)in>>v;
   if(!in)return 2;
   I N[2]={68-cut,76-5*(5-cut)};int proof=-1;
   for(int j=0;j<(int)P.size();j++){
     const W&v=P[j]; I M1=0,M2=0;
     I a[2]={LLONG_MAX,LLONG_MAX},b[2]={LLONG_MIN,LLONG_MIN};
     for(int k=0;k<5;k++){I z=ip(v,G[k]); I m=(k>=cut?5:1);M1-=m*z; M2+=320*v[k]*z-m*z*z;}
     for(int k=0;k<(int)V.size();k++){
       int c=k>=l;I z=ip(v,V[k]);a[c]=min(a[c],z);b[c]=max(b[c],z);
     }
     for(int k=0;k<5;k++){int c=k>=cut;I z=ip(v,G[k]);a[c]=min(a[c],z);b[c]=max(b[c],z);}
     if(a[0]==LLONG_MAX||a[1]==LLONG_MAX)return 3;
     if(M1<N[0]*a[0]+N[1]*a[1]||M1>N[0]*b[0]+N[1]*b[1]){proof=j;break;}
     for(I t:{a[0]+b[0],a[1]+b[1]}){
       I u=N[0]*max(a[0]*(a[0]-t),b[0]*(b[0]-t))+N[1]*max(a[1]*(a[1]-t),b[1]*(b[1]-t));
       if(M2-t*M1>u){proof=j;break;}
     }
     if(proof>=0)break;
   }
   if(proof>=0)closed++;
   else cout<<i<<'\t'<<line<<'\n';
   i++;
 }
 cerr<<i<<" rows "<<closed<<" closed "<<i-closed<<" retained\n";
}
