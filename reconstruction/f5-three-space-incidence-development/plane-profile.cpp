#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <algorithm>
using namespace std;
array<array<int,6>,25> inc;array<int,30> occ{};
array<map<int,uint64_t>,12> p3;array<map<vector<int>,uint64_t>,12> pr;array<uint64_t,12> cnt{};
void dfs(int p,int k){
 if(p==25){assert(k<=11);++cnt[k];int t=count(occ.begin(),occ.end(),3);++p3[k][t];vector<int> d;for(int j=0;j<6;++j){int a=0,b=0;for(int l=0;l<5;++l){a+=occ[5*j+l]==2;b+=occ[5*j+l]==3;}d.push_back(10*a+b);}sort(d.begin(),d.end());++pr[k][d];return;}
 dfs(p+1,k);for(int l:inc[p])if(occ[l]==3)return;for(int l:inc[p])++occ[l];dfs(p+1,k+1);for(int l:inc[p])--occ[l];
}
int main(){for(int x=0;x<5;++x)for(int y=0;y<5;++y){for(int m=0;m<5;++m)inc[5*x+y][m]=5*m+(y-m*x+25)%5;inc[5*x+y][5]=25+x;}dfs(0,0);
 cout<<"size,t3,count\n";for(int k=0;k<=11;++k)for(auto [t,c]:p3[k])cout<<k<<","<<t<<","<<c<<"\n";
 cerr<<"Profiles of dense planes\n";for(int k=0;k<=11;++k){cerr<<k<<" "<<pr[k].size()<<" profiles\n";for(auto [d,c]:pr[k]){for(int a:d)cerr<<a<<" ";cerr<<": "<<c<<"\n";}}
}

