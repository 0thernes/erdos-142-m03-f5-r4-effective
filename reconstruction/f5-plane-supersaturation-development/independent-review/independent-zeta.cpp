#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <algorithm>
#include <bit>
#include <set>
using namespace std;
int main(){
 const uint32_t N=1u<<25; vector<uint8_t> z(N,0);set<uint32_t> lines;
 // Independently generate affine lines via linear equations, then omit one point.
 for(int a=0;a<5;++a)for(int b=0;b<5;++b){uint32_t L=0;for(int x=0;x<5;++x)L|=1u<<(5*x+(a*x+b)%5);lines.insert(L);}
 for(int x=0;x<5;++x)lines.insert(31u<<(5*x));assert(lines.size()==30);
 set<uint32_t> pats;
 for(auto L:lines)for(int i=0;i<25;++i)if(L>>i&1)pats.insert(L^(1u<<i));assert(pats.size()==150);
 for(auto p:pats)z[p]=1;
 // Subset zeta transform: after bit i, sum over choices of removed bits <=i.
 for(uint32_t b=1;b<N;b*=2)for(uint32_t lo=0;lo<N;lo+=2*b)for(uint32_t j=0;j<b;++j)z[lo+b+j]+=z[lo+j];
 array<int,26> best;best.fill(151);array<uint64_t,26> opt{},total{},count_sum{};array<uint32_t,26> wit{};
 for(uint32_t x=0;x<N;++x){int k=popcount(x);++total[k];count_sum[k]+=z[x];if(z[x]<best[k]){best[k]=z[x];opt[k]=1;wit[k]=x;}else if(z[x]==best[k])++opt[k];}
 assert(z.back()==150);
 cout<<"size,distinct_four_sets,ordered_AP,optimal_count,witness_mask,subsets,aggregate_four_sets\n";
 for(int k=0;k<=25;++k){int c=0;for(auto p:pats)c+=(wit[k]&p)==p;assert(c==best[k]&&popcount(wit[k])==k);cout<<k<<","<<best[k]<<","<<4*best[k]<<","<<opt[k]<<","<<wit[k]<<","<<total[k]<<","<<count_sum[k]<<"\n";}
}
