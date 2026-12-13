// Exact, outward fixed-point replay. Floating point only proposes separators.
// Inputs t represent dyadics t/2^58, with certified coordinate error at most 2^-57.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <vector>
using Z=__int128_t;
constexpr Z Q=Z(1)<<48;
Z fl(Z x,Z q) { return x>=0 ? x/q : -1-(-(x+1))/q; }
Z ce(Z x,Z q) { return x/q+Z(x>0 && x%q!=0); }
Z times(Z x,Z y) {
    Z z;
    if (__builtin_mul_overflow(x,y,&z)) throw std::overflow_error("interval endpoint product");
    return z;
}
Z plus_checked(Z x,Z y) {
    Z z;
    if (__builtin_add_overflow(x,y,&z)) throw std::overflow_error("interval endpoint sum");
    return z;
}
Z minus_checked(Z x,Z y) {
    Z z;
    if (__builtin_sub_overflow(x,y,&z)) throw std::overflow_error("interval endpoint difference");
    return z;
}
struct I {
    Z lo,hi;
    I(Z a=0):lo(times(a,Q)),hi(lo){}
    I(Z l,Z h):lo(l),hi(h){}
    static I coord(std::int64_t t) { return {fl(Z(t)-2,1024),ce(Z(t)+2,1024)}; }
    I operator+(I b)const{return {plus_checked(lo,b.lo),plus_checked(hi,b.hi)};}
    I operator-(I b)const{return {minus_checked(lo,b.hi),minus_checked(hi,b.lo)};}
    I operator-()const{return {minus_checked(0,hi),minus_checked(0,lo)};}
    I operator*(I b)const{
        auto [mn,mx]=std::minmax({times(lo,b.lo),times(lo,b.hi),times(hi,b.lo),times(hi,b.hi)});
        return {fl(mn,Q),ce(mx,Q)};
    }
    I sq() const {
        auto [mn,mx]=std::minmax({times(lo,lo),times(hi,hi)});
        return {lo<=0 && 0<=hi?0:fl(mn,Q),ce(mx,Q)};
    }
};
template<class T> T sq(T x){return x*x;}
template<> I sq(I x){return x.sq();}
template<class T> struct V {
    T x,y;
    V operator+(V b)const{return{x+b.x,y+b.y};}
    V operator-(V b)const{return{x-b.x,y-b.y};}
    V operator*(T a)const{return{x*a,y*a};}
    T dot(V b)const{return x*b.x+y*b.y;}
    T norm()const{return sq(x)+sq(y);}
    V quarter()const{return{-y,x};}
};
template<class T> struct Chord {V<T> s;T t;};
template<class T> struct PairData {V<T> d,J;T N,v,H;V<T> X;};
template<class T> PairData<T> pair_data(Chord<T> a,Chord<T> b){
    auto d=b.s-a.s;
    auto N=d.norm();
    auto v=T(2)*(b.t-a.t)-d.dot(a.s);
    return {d,d.quarter(),N,v,T(2)*N*(T(1)-a.t)-sq(v),a.s*N+d*v};
}
template<class T> T sep(Chord<T> a,PairData<T> p,Chord<T> z){
    auto S=a.s-z.s;
    auto L=S.dot(p.X)+T(2)*p.N*(z.t-a.t);
    auto M=S.dot(p.J);
    return sq(L)-p.H*sq(M);
}
struct Label {int a,b;};
void scan(int n,const std::vector<V<I>>& p,const std::vector<V<double>>& p0){
    std::vector<Label> labels;
    std::vector<Chord<I>> x;
    std::vector<Chord<double>> y;
    std::vector<std::vector<int>> incident(n),idx(n,std::vector<int>(n,-1));
    for(int a=0;a<n;++a) for(int b=a+1;b<n;++b){
        int i=static_cast<int>(labels.size());
        idx[a][b]=idx[b][a]=i;
        incident[a].push_back(i); incident[b].push_back(i);
        labels.push_back({a,b});
        x.push_back({p[a]+p[b],p[a].dot(p[b])});
        y.push_back({p0[a]+p0[b],p0[a].dot(p0[b])});
    }
    std::int64_t disjoint=0,separated=0,unclear=0;
    for(int a:incident[0]) for(int b=0;b<(int)labels.size();++b){
        auto A=labels[a],B=labels[b];
        if(B.a==0||A.b==B.a||A.b==B.b||((B.a<A.b)!=(B.b<A.b))) continue;
        auto X=pair_data(x[a],x[b]);
        if(X.H.hi<=0){++disjoint;continue;}
        auto Y=pair_data(y[a],y[b]);
        auto valid=[&](int c){return c>=0&&c!=a&&c!=b;};
        auto try_fast=[&](int c){return valid(c)&&sep(y[a],Y,y[c])<0&&sep(x[a],X,x[c]).hi<0;};
        bool found=false;
        for(int i:{A.a,A.b}) for(int j:{B.a,B.b}) if(!found) found=try_fast(idx[i][j]);
        for(int i:{A.a,A.b,B.a,B.b}) if(!found) for(int c:incident[i]) if(try_fast(c)){found=true;break;}
        if(!found) for(int c=0;c<(int)labels.size();++c) if(try_fast(c)){found=true;break;}
        // A numerical heuristic can never prevent the exact fallback.
        if(!found) for(int c=0;c<(int)labels.size();++c)
            if(valid(c)&&sep(x[a],X,x[c]).hi<0){found=true;break;}
        if(found) ++separated;
        else {
            ++unclear;
            std::cout<<"unresolved "<<n<<" "<<A.a<<" "<<A.b<<" "<<B.a<<" "<<B.b<<'\n';
        }
    }
    if(disjoint+separated+unclear!=std::int64_t(n-1)*(n-2)*(n-3)/3)
        throw std::runtime_error("anchored coverage count mismatch");
    std::cout<<"order "<<n<<" disjoint "<<disjoint<<" separated "<<separated<<" unresolved "<<unclear<<std::endl;
}
int main(int argc,char**argv){
    if(argc!=4)return 2;
    std::ifstream in(argv[1]);
    auto parse_order=[](std::string_view argument,int& order) {
        if(argument.empty()) return false;
        auto r=std::from_chars(argument.data(),argument.data()+argument.size(),order);
        return r.ec==std::errc() && r.ptr==argument.data()+argument.size();
    };
    int lo=0,hi=0;
    if(!parse_order(argv[2],lo)||!parse_order(argv[3],hi)||
       lo<3||hi>235||lo>hi||lo%2!=1||hi%2!=1)return 2;
    for(int n=3;n<=235;n+=2){
        int m;
        if(!(in>>m)||m!=n)return 3;
        std::vector<V<I>> p(n);
        std::vector<V<double>> p0(n);
        for(int j=0;j<n;++j){
            std::int64_t x,y;
            if(!(in>>x>>y)||x<-(1LL<<58)||x>(1LL<<58)||y<-(1LL<<58)||y>(1LL<<58))return 4;
            p[j]={I::coord(x),I::coord(y)};
            p0[j]={double(x)*0x1p-58,double(y)*0x1p-58};
        }
        if(lo<=n && n<=hi) scan(n,p,p0);
    }
    in >> std::ws;
    return in.eof() ? 0 : 5;
}
