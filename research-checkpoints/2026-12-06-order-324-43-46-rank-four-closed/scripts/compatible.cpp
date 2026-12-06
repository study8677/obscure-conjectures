#define main directional_replay
#include "directions.cpp"
#undef main

// For the tested 324-43-46 row, 0=low, 1=high, z=adjacency.
static bool allowed_case(int a,int b,I p,int z) {
    const I d=a?46:43, e=b?46:43;
    if((108*p+1728)%324) return false;
    const I k=(108*p+1728)/324+(d+e-84)*z;
    if(k<max(I(0),d+e-2*z-322) || k>min(d,e)-z) return false;
    // Unscaled projection matrices multiplied by 324.
    const auto Y=[](I d) { return 324*(d*d+(1-6-36)*d+6*36)-6*36; };
    // At root 36 the polynomial (L-6I)(L-48I) is negative;
    // adding 6*48 J to its negative 324 scaling zeros the constant mode.
    const auto diag36=[](I d) { return -324*(d*d+(1-6-48)*d+6*48)+6*48; };
    const I m36=-324*(k+(6+48-d-e)*z)+6*48;
    const I m48=324*(k+(6+36-d-e)*z)-6*36;
    return m36*m36<=diag36(d)*diag36(e) && m48*m48<=Y(d)*Y(e);
}
static bool any_edge(int a,int b,I p) {
    return allowed_case(a,b,p,0)||allowed_case(a,b,p,1);
}
#ifndef ADJACENCY_TABLE_ONLY
int main(){
    ios::sync_with_stdio(false); cin.tie(nullptr);
    string line; I total=0, no_pair=0, no_moment=0, open=0;
    while(getline(cin,line)) {
        ++total;
        istringstream in(line); array<R,4> A{};
        for(auto& row:A) for(I& x:row) if(!(in>>x)) return 2;
        I det,cut,lo,hi;if(!(in>>det>>cut>>lo>>hi)||cut!=0) return 3;
        bool good=true;
        for(int i=0;i<4;i++)for(int j=i+1;j<4;j++) if(!any_edge(1,1,A[i][j]))good=false;
        if(!good){++no_pair;continue;}
        vector<R> W[2];
        for(int kind:{0,1})for(int j=0;j<(kind?hi:lo);j++){
            R v;for(I& x:v) if(!(in>>x)) return 4;
            bool checked=true;for(I x:v) checked=checked&&any_edge(1,kind,x);
            if(checked)W[kind].push_back(v);
        }
        I junk;if(in>>junk)return 5;
        if(rejects(A,W,0,92,232,3780)){++no_moment;continue;}
        ++open; cout<<line<<'\n';
    }
    cerr<<total<<' '<<no_pair<<' '<<no_moment<<' '<<open<<'\n';
}
#endif
