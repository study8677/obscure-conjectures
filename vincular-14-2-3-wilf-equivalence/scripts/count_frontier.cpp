#include <bit>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using U=std::uint64_t;
using M=std::uint32_t;
M between[25][25];
int n;
std::vector<U> memoA;
std::unordered_map<U,U> memoB;
M high(M m){return M(1)<<(31-std::countl_zero(m));}
U countA(M free,int last){
    if(!free)return 1;
    U &cache=memoA[(std::size_t(free)*n)+last];
    if(cache!=~U(0))return cache;
    U sum=0;
    for(M picks=free;picks;picks&=picks-1){
        int x=std::countr_zero(picks);
        M inner=between[last][x], prior=inner&~free, after=inner&free;
        if(prior&&after&&high(after)> (prior&-prior))continue;
        sum+=countA(free^(M(1)<<x),x);
    }
    return cache=sum;
}
U countB(M free,M locks,int last){
    if(!free)return 1;
    U key=(U(free)<<29)|(U(locks)<<5)|last;
    auto it=memoB.find(key);
    if(it!=memoB.end())return it->second;
    U sum=0;
    for(M picks=free&~locks;picks;picks&=picks-1){
        int x=std::countr_zero(picks);
        M bit=M(1)<<x,rem=free^bit,lo=rem&(bit-1),inner=rem&between[last][x];
        M next=lo?locks&~high(lo):locks;
        if(inner)next|=inner^high(inner);
        sum+=countB(rem,next,x);
    }
    memoB.emplace(key,sum);
    return sum;
}
int main(int argc,char**argv){
    int first=argc>1?std::stoi(argv[1]):1, last=argc>2?std::stoi(argv[2]):17;
    if(first<1||last<first||last>20)return 2;
    for(int i=0;i<25;++i)for(int j=i+1;j<25;++j)
        between[i][j]=(M(1)<<j)-(M(1)<<(i+1));
    for(n=first;n<=last;++n){
        U a=0,b=0;M all=(M(1)<<n)-1;
        memoA.assign(std::size_t(all+1)*n,~U(0));
        memoB.clear();
        for(int i=0;i<n;++i)a+=countA(all^(M(1)<<i),i);
        std::cout<<"n="<<n<<" 2-14-3="<<a<<std::flush;
        for(int i=0;i<n;++i)b+=countB(all^(M(1)<<i),0,i);
        std::cout<<" 14-2-3="<<b<<" lock_states="<<memoB.size()<<((a!=b)?" DIFFER":"")<<std::endl;
        if(a!=b)return 1;
    }
}
