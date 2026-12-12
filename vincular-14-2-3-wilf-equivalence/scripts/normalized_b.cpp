#include <bit>
#include <algorithm>
#include <string>
#include <cstdint>
#include <iostream>
#include <unordered_map>
using U=std::uint64_t;
using M=std::uint32_t;
using Big=__uint128_t;
std::string decimal(Big x){
    if(!x)return "0";
    std::string s;
    for(;x;x/=10)s.push_back(char('0'+x%10));
    std::reverse(s.begin(),s.end());
    return s;
}
std::unordered_map<U,Big> memo;
M lower(int k){return (M(1)<<k)-1;}
Big count(int m,int gap,M locks) {
    if(!m)return 1;
    U key=(U(locks)<<10)|(gap<<5)|m;
    if(auto i=memo.find(key);i!=memo.end())return i->second;
    Big total=0;
    for(M cand=lower(m)&~locks;cand;cand&=cand-1){
        int x=std::countr_zero(cand);
        M next=(locks&lower(x))|((locks>>(x+1))<<x);
        if(x>0)next&=~(M(1)<<(x-1));
        if(x>=gap+2)next|=lower(x-1)^lower(gap);
        total+=count(m-1,x,next);
    }
    return memo.emplace(key,total).first->second;
}
int main(int argc,char**argv) {
    int end=argc>1?std::stoi(argv[1]):20;
    if(end<1||end>30)return 2;
    for(int n=1;n<=end;++n) {
        Big sum=0;
        for(int i=0;i<n;++i)sum+=count(n-1,i,0);
        std::cout<<n<<" "<<decimal(sum)<<" normalized_states="<<memo.size()<<std::endl;
    }
}
