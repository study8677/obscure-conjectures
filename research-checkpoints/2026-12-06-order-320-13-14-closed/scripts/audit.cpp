#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using U=uint64_t;
int pc(U x){return __builtin_popcountll(x);}
int low(U x){assert(x);return __builtin_ctzll(x);}
U bit(int x){return U(1)<<x;}
struct Audit{
    std::vector<U> edge,minus;
    U calls=0;
    bool bad(U take,U todo){
        U all=take|todo;
        if(pc(all)<10 || pc(take)>28)return true;
        for(U q=take;q;q&=q-1){
            int i=low(q);
            if((minus[i]&take) || pc(edge[i]&all)<9 || pc(edge[i]&take)>13)return true;
            for(U r=q&(q-1);r;r&=r-1){
                int j=low(r);
                if(pc(edge[i]&edge[j]&take)>(edge[i]&bit(j)?8:6))return true;
            }
        }
        return false;
    }
    bool exists(U take,U todo){
        ++calls;
        if(bad(take,todo))return false;
        if(!todo){
            for(U s=take;s;s&=s-1)if(!(pc(edge[low(s)]&take)&1))return false;
            return true;
        }
        // Fixed index order. No common-neighbor saturation propagation.
        int i=low(todo);todo^=bit(i);
        return exists(take|bit(i),todo) || exists(take,todo);
    }
};
int main(){
    int cost,n,z,dirs=0;
    while(std::cin>>cost>>n){
        for(int i=0;i<7;++i)std::cin>>z;
        assert(n<64);
        Audit A;
        A.edge.resize(n);A.minus.resize(n);
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            std::cin>>z;
            if(z==1)A.edge[i]|=bit(j);
            if(z<0)A.minus[i]|=bit(j);
        }
        // Strip the 9-core, using a different screening rule from census.cpp.
        U pool=bit(n)-1,before;
        do {
            before=pool;
            for(U p=pool;p;p&=p-1)if(pc(A.edge[low(p)]&before)<9)pool&=~bit(low(p));
        }while(before!=pool);
        if(pool){
            assert(!A.exists(0,pool));
            std::cout<<"AUDIT "<<cost<<" "<<pc(pool)<<" "<<A.calls<<"\n";
        }
        ++dirs;
    }
    std::cout<<"DIRECTIONS "<<dirs<<"\n";
}
