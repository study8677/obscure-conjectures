#define ADJACENCY_TABLE_ONLY
#include "compatible.cpp"
int main() {
 for(int i=0;i<2;i++)for(int j=i;j<2;j++)for(I p=-62;p<=62;p++)for(int z=0;z<2;z++)
    if(allowed_case(i,j,p,z)) cout<<i<<' '<<j<<' '<<p<<' '<<z<<'\n';
}
