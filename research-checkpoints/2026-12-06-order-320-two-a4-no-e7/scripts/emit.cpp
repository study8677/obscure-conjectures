#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using U=uint64_t;
int pc(U x){return __builtin_popcountll(x);}
int first(U x){assert(x);return __builtin_ctzll(x);}
U bit(int i){return U(1)<<i;}
struct Census{
    int n;
    U pos[64]{}, neg[64]{};
    std::map<int,U> ans;
    U nodes=0;
    void go(U sel,U pool){
        ++nodes;
        if(pc(sel)>28 || pc(sel|pool)<11)return;
        while(true){
            U before=pool;
            for(U s=sel;s;s&=s-1){
                int i=first(s);
                pool&=~neg[i];
                int d=pc(pos[i]&sel);
                if(d>16)return;
                if(d==16)pool&=~pos[i];
                for(U t=s&(s-1);t;t&=t-1){
                    int j=first(t),cap=(pos[i]&bit(j))?100:100;
                    U common=pos[i]&pos[j];
                    int q=pc(sel&common);
                    if(q>cap)return;
                    if(q==cap)pool&=~common;
                }
            }
            for(U p=pool;p;p&=p-1){
                int i=first(p);
                if(pc(pos[i]&(sel|pool))<10)pool&=~bit(i);
            }
            if(before==pool)break;
        }
        if(pc(sel|pool)<11)return;
        for(U s=sel;s;s&=s-1){
            int i=first(s),d=pc(pos[i]&sel),hi=pc(pos[i]&(sel|pool));
            int ok=std::max(d,10); if((ok&1)!=0)++ok;
            if(ok>std::min(hi,16))return;
        }
        if(!pool){
            ++ans[pc(sel)];
            if(pc(sel)>=18)std::cout<<"MASK "<<std::hex<<sel<<std::dec<<"\n";
            if(pc(sel)==16) for(U z=sel;z;z&=z-1)assert(pc(pos[first(z)]&sel)==10);
            return;
        }
        int i=first(pool);
        for(U p=pool;p;p&=p-1){
            int j=first(p);
            if(pc(pool&(neg[j]|pos[j]))>pc(pool&(neg[i]|pos[i])))i=j;
        }
        pool&=~bit(i);
        go(sel|bit(i),pool);
        go(sel,pool);
    }
};
int main(){
    int cost,n;
    while(std::cin>>cost>>n){
        assert(0<=n && n<64);
        std::array<int,7> key;
        for(auto &k:key)std::cin>>k;
        Census S{}; S.n=n;
        for(int i=0;i<n;++i)
            for(int j=0;j<n;++j){
                int x;std::cin>>x;
                if(x==1)S.pos[i]|=bit(j);
                if(x<0)S.neg[i]|=bit(j);
            }
        S.go(0,bit(n)-1);
        std::cout<<cost<<" ";
        for(int k:key)std::cout<<k;
        std::cout<<" "<<n<<" "<<S.nodes;
        for(auto [m,q]:S.ans)std::cout<<" "<<m<<":"<<q;
        std::cout<<"\n";
    }
}
