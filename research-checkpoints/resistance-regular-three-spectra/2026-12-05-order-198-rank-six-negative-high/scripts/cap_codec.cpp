#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <stdexcept>
using namespace std;
constexpr unsigned R=6,C=365,B=59000;
using V=array<int,R>;
void need(bool b){if(!b)throw runtime_error("invalid projection certificate");}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 array<int,729> rank;rank.fill(-1);array<V,364> p{};
 unsigned k=0;
 for(unsigned u=1;u<729;u++){
  unsigned n=u;V v{};int lead=0;
  for(auto& t:v){t=n%3-1;n/=3;if(!lead)lead=t;}
  if(lead==1){need(k<p.size());rank[u]=k;p[k++]=v;}
 }
 // ternary all-zero word is 364; each nonzero vector has one sign with first nonzero positive.
 need(k==364);
 uint64_t i=0;string tag;
 if(argc==2&&string(argv[1])=="pack"){
  uint64_t row;
  while(cin>>row>>tag){
   need(row==i++);unsigned word;
   if(tag=="KEEP")word=B;
   else if(tag=="CAP")word=B+1;
   else if(tag=="NEG"){unsigned j;need(bool(cin>>j)&&j<65536-B-2);word=B+2+j;}
   else if(tag=="D"){
    int s;need(bool(cin>>s));unsigned u=0,t=1;for(unsigned j=0;j<R;j++){int x;need(bool(cin>>x)&&-1<=x&&x<=1);u+=t*(x+1);t*=3;}
    need(rank[u]>=0&&s>=-101&&s<=59);word=(s+101)*C+rank[u];need(word<B);
   }else throw runtime_error("unknown tag");
   cout.put(char(word&255));cout.put(char(word>>8));
  }
  need(cin.eof());
 }else if(argc==2&&string(argv[1])=="unpack"){
  int a;
  while((a=cin.get())!=EOF){
   int b=cin.get();need(b!=EOF);unsigned word=a+256*b;
   cout<<i++<<' ';
   if(word==B)cout<<"KEEP\n";
   else if(word==B+1)cout<<"CAP\n";
   else if(word>B)cout<<"NEG "<<word-B-2<<'\n';
   else{
    unsigned j=word%C;need(j<p.size()&&word/C<=160);
    cout<<"D "<<int(word/C)-101;for(int v:p[j])cout<<' '<<v;cout<<'\n';
   }
  }
 }else return 2;
}
