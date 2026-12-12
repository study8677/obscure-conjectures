#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <algorithm>
using M=std::uint32_t;
using U=std::uint64_t;
using H=std::unordered_map<U,U>;
int n;
int v[16];
H permHist,invHist;
U key(M max,unsigned zero,unsigned rmin,M miss) {
    return (U(max)<<24)|(U(miss)<<8)|(zero<<4)|rmin;
}
void permutation(M free,int depth,int last,int cap,U thresholds,unsigned rmin,unsigned asc,M lmin,M top){
    if(depth==n){
        unsigned rmax=0; int hi=-1;
        for(int i=n-1;i>=0;--i) {
            if(v[i]>hi){++rmax;hi=v[i];}
        }
        ++permHist[key(lmin,rmin,rmax,top| (M(1)<<n))];
        return;
    }
    M used=((M(1)<<n)-1)^free;
    for(M cand=free&((M(1)<<cap)-1);cand;cand&=cand-1){
        int x=std::countr_zero(cand);
        M bit=M(1)<<x, lower=bit-1;
        M rem=free^bit;
        int newCap=std::min(cap,int((thresholds>>(4*x))&15)+1);
        U next=thresholds;
        bool addAsc=depth&&last<x;
        if(addAsc){
            for(M lo=rem&((M(1)<<last)-1);lo;lo&=lo-1){
                int i=std::countr_zero(lo);
                if(int((next>>(4*i))&15)>x)
                    next=(next&~(U(15)<<(4*i)))|(U(x)<<(4*i));
            }
        }
        v[depth]=x;
        permutation(rem,depth+1,x,newCap,next,rmin+!(rem&lower),asc+addAsc,
                    lmin|((used&lower)?0:bit),top | (addAsc?(M(1)<<x):0));
    }
}
void inversion(M used,int depth,int lower,unsigned zero,unsigned rep,M max){
    if(depth==n){
        int k=n; unsigned rmin=0;
        for(int i=n-1;i>=0;--i)if(v[i]<k){k=v[i];++rmin;}
        ++invHist[key(max,zero,rmin,((M(1)<<(n+1))-2)^ (used&~M(1)))];
        return;
    }
    for(int x=lower;x<=depth;++x){
        M u=M(1)<<x;
        bool repeated=used&u;
        v[depth]=x;
        inversion(used|u,depth+1,repeated?x:lower,zero+(x==0),rep+repeated,
                  max|(x==depth?(M(1)<<depth):0));
    }
}
int main(int argc,char**argv){
    int a=argc>1?std::stoi(argv[1]):1,b=argc>2?std::stoi(argv[2]):12;
    if(a<1||b<a||b>15)return 2;
    for(n=a;n<=b;++n){
        permHist.clear();invHist.clear();
        permutation((M(1)<<n)-1,0,0,n,~U(0),0,0,0,0);
        inversion(0,0,0,0,0,0);
        U p=0,q=0;for(auto&&[k,c]:permHist)p+=c;for(auto&&[k,c]:invHist)q+=c;
        std::cout<<"n="<<n<<" permutation_count="<<p<<" inversion_count="<<q
                 <<" classes="<<permHist.size()<<" refined_equal="<<(permHist==invHist)<<std::endl;
        if(permHist!=invHist){
            for(auto&&[k,c]:permHist)if(!invHist.contains(k)||c!=invHist.at(k)){
                std::cout<<"mismatch max_mask="<<(k>>24)<<" unused_mask="<<((k>>8)&65535)
                         <<" zero="<<((k>>4)&15)<<" rmin="<<(k&15)<<" "<<c<<" "
                         <<(invHist.contains(k)?invHist.at(k):0)<<std::endl;
                break;
            }
            return 1;
        }
    }
}
