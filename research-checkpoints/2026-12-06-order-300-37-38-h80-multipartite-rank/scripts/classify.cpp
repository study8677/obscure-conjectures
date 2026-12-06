#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using Mask=unsigned;using Row=array<int,12>;using Mat=array<Row,12>;using Edge=array<int,6>;
vector<vector<int>> parts;vector<Mask> L;vector<int> chosen;vector<int> deg(12),pid(12),ix;
array<int,6> Is={0,0,0,1,1,2},Js={1,2,3,2,3,3};
long long fams=0,matrices=0,capacityfail=0;
int mod(int v){v%=101;return v<0?v+101:v;}
int inv[101];
int rankmod(Mat M,int d){
 for(int i=0;i<d;i++)for(int j=0;j<d;j++)M[i][j]=mod(M[i][j]);
 int r=0;
 for(int k=0;k<d;k++){
  int i=r;while(i<d&&!M[i][k])i++;
  if(i==d)continue;
  if(i!=r)swap(M[i],M[r]);
  int v=inv[M[r][k]];
  for(int j=r+1;j<d;j++)if(M[j][k]){
   int f=mod(M[j][k]*v);
   for(int a=k+1;a<d;a++)M[j][a]=mod(M[j][a]-f*M[r][a]);
   M[j][k]=0;
  }
  if(++r>5)return r;
 }
 return r;
}
vector<Edge> rosters(vector<int>A){
 vector<Edge> R;
 if(A.size()==2){
  if(A[0]==A[1])R.push_back({A[0],0,0,0,0,0});
  return R;
 }
 if(A.size()==3){
  int x=A[0]+A[1]-A[2],y=A[0]+A[2]-A[1],z=A[1]+A[2]-A[0];
  if(min({x,y,z})>=0&&x%2==0&&y%2==0&&z%2==0)R.push_back({x/2,y/2,0,z/2,0,0});
  return R;
 }
 for(int x=0;x<=min(A[0],A[1]);x++)for(int y=0;y<=min(A[0]-x,A[2]);y++){
  int z=A[0]-x-y;if(z>A[3])continue;
  int b=A[1]-x,c=A[2]-y,d=A[3]-z;
  int u=b+c-d,v=b+d-c,w=c+d-b;
  if(min({u,v,w})<0||(u%2)||(v%2)||(w%2))continue;
  R.push_back({x,y,z,u/2,v/2,w/2});
 }
 return R;
}
void matvisit(int p,Mat &M,const vector<vector<Edge>>&R){
 if(p==(int)parts.size()){
  matrices++;Mat B{};int d=ix.size();
  for(int i=0;i<d;i++)for(int j=0;j<d;j++)B[i][j]=M[ix[i]][ix[j]];
  if(rankmod(B,d)<=5){
   cout<<"OPEN";for(int m:chosen)cout<<" "<<L[m];
   cout<<" |";for(int i=0;i<d;i++)for(int j=i+1;j<d;j++)cout<<" "<<B[i][j];
   cout<<"\n";
  }
  return;
 }
 int n=parts[p].size();
 for(const auto &E:R[p]){
   for(int j=0;j<6;j++){
     if(Is[j]>=n||Js[j]>=n)continue;
     int a=parts[p][Is[j]],b=parts[p][Js[j]];
     M[a][b]+=4*E[j];M[b][a]+=4*E[j];
   }
   matvisit(p+1,M,R);
   for(int j=0;j<6;j++){
     if(Is[j]>=n||Js[j]>=n)continue;
     int a=parts[p][Is[j]],b=parts[p][Js[j]];
     M[a][b]-=4*E[j];M[b][a]-=4*E[j];
   }
 }
}
void check(){
 fams++;
 int h=chosen.size();Row count{},A{};Mat M{};vector<vector<Edge>>R;
 for(int z:chosen)for(int j=0;j<12;j++)count[j]+=(L[z]>>j)&1;
 for(int i=0;i<12;i++){
  A[i]=20-deg[i]-h/2+count[i];assert(A[i]>=0);
  for(int j=0;j<12;j++){
   M[i][j]=-4+(i==j ? 4*(deg[i]-10+A[i]) : 4*(pid[i]!=pid[j]));
   for(int z:chosen)M[i][j]+=(((L[z]>>i)^(L[z]>>j))&1)?-1:1;
  }
 }
 for(auto &P:parts){
  vector<int> A0;for(int i:P)A0.push_back(A[i]);
  R.push_back(rosters(A0));
  if(R.back().empty()){capacityfail++;return;}
 }
 matvisit(0,M,R);
}
void visit(int k){
 if(chosen.size()>0&&chosen.size()%2==0)check();
 for(int j=k;j<(int)L.size();j++){
  bool ok=true;for(int i:chosen){int d=__builtin_popcount(L[i]^L[j]);if(d!=4&&d!=6)ok=false;}
  if(ok){chosen.push_back(j);visit(j+1);chosen.pop_back();}
 }
}
int main(){
 for(int u=1;u<101;u++)for(int v=1;v<101;v++)if(u*v%101==1)inv[u]=v;
 for(int choice:{0,4,8}){
  fams=matrices=capacityfail=0;
  parts.clear();L.clear();ix.clear();
  int z=0;
  while(z<12){
   int m=choice==0?3:(z<choice?2:4);vector<int>P;
   ix.push_back(z);
   for(int j=0;j<m;j++){P.push_back(z);deg[z]=12-m;pid[z]=parts.size();if(m>2&&j>0)ix.push_back(z);z++;}
   parts.push_back(P);
  }
  int H=choice==0?54:48+choice;
  for(unsigned s=1;s<(1u<<12);s++){
   int p=-1,sum=0;bool ok=true;
   for(int i=0;i<12;i++)if((s>>i)&1){sum+=deg[i];if(p!=-1&&p!=pid[i])ok=false;p=pid[i];}
   if(ok&&H-sum<=37&&(H-sum)%2==0)L.push_back(s);
  }
  visit(0);
  cout<<"SUMMARY "<<choice<<" "<<L.size()<<" "<<fams<<" "<<capacityfail<<" "<<matrices<<"\n";
 }
}
