// Independent Gray traversal maintaining both binomial line counts.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <bit>
#include <set>
using namespace std;
int main(int argc,char**argv){
 assert(argc==2);
 set<uint32_t> lineset;
 for(int x=0;x<25;++x)for(int h=1;h<25;++h){
  uint32_t l=0;for(int j=0;j<5;++j)l|=1u<<(5*((x/5+j*(h/5))%5)+(x%5+j*(h%5))%5);
  lineset.insert(l);
 }
 assert(lineset.size()==30);
 array<array<int,6>,25> inc{};array<int,25> ni{};
 int k=0;
 for(auto l:lineset){for(int x=0;x<25;++x)if(l>>x&1u){assert(ni[x]<6);inc[x][ni[x]++]=k;}++k;}
 for(auto a:ni)assert(a==6);
 constexpr int C4[6]={0,0,0,0,1,5},C3[6]={0,0,0,1,4,10};
 uint64_t counts[26][151]{},freeT[26][301]{};
 int lo[26][151],hi[26][151];
 for(int s=0;s<26;++s)for(int m=0;m<151;++m){lo[s][m]=301;hi[s][m]=-1;}
 int occ[30]{},size=0,m=0,t=0;uint32_t prev=0;
 for(uint32_t i=0;i<(1u<<25);++i){
  uint32_t x=i^(i>>1);
  if(i){
   int v=countr_zero(x^prev),d=(x>>v&1u)?1:-1;size+=d;
   for(auto l:inc[v]){int old=occ[l];occ[l]+=d;assert(occ[l]>=0&&occ[l]<=5);m+=C4[occ[l]]-C4[old];t+=C3[occ[l]]-C3[old];}
  }
  assert(size==popcount(x)&&m>=0&&m<=150&&t>=0&&t<=300);
  ++counts[size][m];lo[size][m]=min(lo[size][m],t);hi[size][m]=max(hi[size][m],t);
  if(!m)++freeT[size][t];
  prev=x;
 }
 cout<<"size,four_sets,min_collinear_triples,max_collinear_triples,count\n";
 for(int s=0;s<26;++s)for(int m=0;m<151;++m)if(counts[s][m])cout<<s<<","<<m<<","<<lo[s][m]<<","<<hi[s][m]<<","<<counts[s][m]<<"\n";
 ofstream f(argv[1]);f<<"size,t3,count\n";
 for(int s=0;s<26;++s)for(int t=0;t<301;++t)if(freeT[s][t])f<<s<<","<<t<<","<<freeT[s][t]<<"\n";
}
