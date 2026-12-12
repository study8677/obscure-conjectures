#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
using U=std::uint64_t;
using M=std::uint32_t;
M between[16][16];
int n;
U countA(M free,M forbidden,int last){
    if(!free)return 1;
    U sum=0;
    for(M picks=free&~forbidden;picks;picks&=picks-1){
        int x=std::countr_zero(picks);
        M mask=M(1)<<x,next=forbidden,rem=free^mask;
        M inner=between[last][x];
        const M prior=inner&~free;
        if(prior)next|=between[std::countr_zero(prior)][x];
        sum+=countA(rem,next&rem,x);
    }
    return sum;
}
U countB(M free,M forbidden,U spans,int last){
    if(!free)return 1;
    U sum=0;
    for(M picks=free&~forbidden;picks;picks&=picks-1){
        int x=std::countr_zero(picks);
        M mask=M(1)<<x,rem=free^mask;
        int c=(spans>>(4*x))&15;
        M next=(forbidden|between[x][c])&rem;
        U to=spans;
        for(M inner=between[last][x]&rem&~next;inner;inner&=inner-1){
            int i=std::countr_zero(inner),hi=(to>>(4*i))&15;
            if(hi<x)to=(to&~(U(15)<<(4*i)))|(U(x)<<(4*i));
        }
        sum+=countB(rem,next,to,x);
    }
    return sum;
}
int main(int argc,char**argv){
    int first=argc>1?std::stoi(argv[1]):1, last=argc>2?std::stoi(argv[2]):13;
    if(first<1||last<first||last>15)return 2;
    for(int i=0;i<16;++i)for(int j=i+1;j<16;++j)
        between[i][j]=(M(1)<<j)-(M(1)<<(i+1));
    for(n=first;n<=last;++n){
        U a=0,b=0;M all=(M(1)<<n)-1;
        for(int i=0;i<n;++i)a+=countA(all^(M(1)<<i),0,i);
        std::cout<<"n="<<n<<" 2-14-3="<<a<<std::flush;
        for(int i=0;i<n;++i)b+=countB(all^(M(1)<<i),0,0,i);
        std::cout<<" 14-2-3="<<b<<((a!=b)?" DIFFER":"")<<std::endl;
        if(a!=b)return 1;
    }
}
