#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
using namespace std;
array<unsigned,32> adj{};
array<array<unsigned,2>,16> pairs{};
array<unsigned long long,17> count{};
void dfs(int i,int m,unsigned mask) {
    if(m+16-i<7)return;
    if(i==16) {
        for(unsigned todo=mask;todo;todo&=todo-1) {
            int j=countr_zero(todo), degree=popcount(mask&adj[j]);
            if(degree<6||degree%2)return;
        }
        ++count[m]; cout<<"mask "<<m<<" "<<mask<<"\n"; return;
    }
    dfs(i+1,m,mask);
    dfs(i+1,m+1,mask|(1u<<pairs[i][0]));
    dfs(i+1,m+1,mask|(1u<<pairs[i][1]));
}
int main(){
    static_assert(sizeof(unsigned)==4);
    for(auto &row:pairs)for(auto &x:row)cin>>x;
    for(auto &x:adj)cin>>x;
    dfs(0,0,0);
    for(int i=7;i<=16;i++)cout<<i<<" "<<count[i]<<"\n";
}
