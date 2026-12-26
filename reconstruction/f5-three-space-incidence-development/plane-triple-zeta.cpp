#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <algorithm>
#include <bit>
#include <set>
using namespace std;
int main(){const uint32_t N=1u<<25;vector<uint8_t> z(N,0);vector<uint16_t> t(N,0);set<uint32_t> lines;
for(int a=0;a<5;++a)for(int b=0;b<5;++b){uint32_t L=0;for(int x=0;x<5;++x)L|=1u<<(5*x+(a*x+b)%5);lines.insert(L);}for(int x=0;x<5;++x)lines.insert(31u<<(5*x));assert(lines.size()==30);
for(auto L:lines)for(uint32_t x=L;x;x=(x-1)&L){int k=popcount(x);if(k==4)++z[x];if(k==3)++t[x];}
for(uint32_t b=1;b<N;b*=2)for(uint32_t lo=0;lo<N;lo+=2*b)for(uint32_t j=0;j<b;++j){z[lo+b+j]+=z[lo+j];t[lo+b+j]+=t[lo+j];}
assert(z.back()==150&&t.back()==300);array<array<int,151>,26> mi,ma;for(auto&r:mi)r.fill(301);for(auto&r:ma)r.fill(-1);array<array<uint64_t,151>,26> ct{};
for(uint32_t x=0;x<N;++x){int k=popcount(x),m=z[x];mi[k][m]=min(mi[k][m],int(t[x]));ma[k][m]=max(ma[k][m],int(t[x]));++ct[k][m];}
cout<<"size,four_sets,min_collinear_triples,max_collinear_triples,count\n";for(int k=0;k<=25;++k)for(int m=0;m<=150;++m)if(ct[k][m])cout<<k<<","<<m<<","<<mi[k][m]<<","<<ma[k][m]<<","<<ct[k][m]<<"\n";
}
