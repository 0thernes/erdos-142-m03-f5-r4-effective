#include <array>
#include <algorithm>
#include <chrono>
#include <random>
#include <iostream>
#include <vector>
#include <set>
#include <cmath>
using namespace std;
array<int,3> v(int x){return {x/25,x/5%5,x%5};}
int id(array<int,3>a){return 25*a[0]+5*a[1]+a[2];}
vector<array<int,5>> lines;array<vector<int>,125> inc;int cost(int n){return n<4?0:n==4?1:5;}
int main(){
 set<array<int,5>> S;for(int x=0;x<125;++x)for(int d=1;d<125;++d){array<int,5>L{};auto a=v(x),b=v(d);for(int k=0;k<5;++k)L[k]=id({(a[0]+k*b[0])%5,(a[1]+k*b[1])%5,(a[2]+k*b[2])%5});sort(L.begin(),L.end());S.insert(L);}lines.assign(S.begin(),S.end());for(int i=0;i<(int)lines.size();++i)for(int p:lines[i])inc[p].push_back(i);cerr<<lines.size()<<" lines\n";
 mt19937_64 rng(20261226);vector<int> A(125);for(int i=0;i<125;++i)A[i]=i;int bestK=0;vector<int> best;
 // Time-bounded multi-start fixed-cardinality exchange; no solver, no optimality claim.
 auto start=chrono::steady_clock::now();
 for(int K=46;K>=32;--K){
  for(int rep=0;rep<20;++rep){
   shuffle(A.begin(),A.end(),rng);vector<int> occ(lines.size(),0);int c=0;for(int i=0;i<K;++i)for(int l:inc[A[i]])++occ[l];for(int u:occ)c+=cost(u);
   vector<int> delta(125);int local=c;double prob[64];for(int it=0;it<180000;++it){
    if(c==0){bestK=K;best.assign(A.begin(),A.begin()+K);sort(best.begin(),best.end());cout<<K;for(int x:best)cout<<","<<x;cout<<"\n";return 0;}
    // Swap selected and unselected; remove then add, exact delta including common line.
    int i=rng()%K,j=K+rng()%(125-K),x=A[i],y=A[j],dc=0;
    for(int l:inc[x]){dc+=cost(occ[l]-1)-cost(occ[l]);--occ[l];}
    for(int l:inc[y]){dc+=cost(occ[l]+1)-cost(occ[l]);++occ[l];}
    double T=1.1*(1.0-(it%30000)/30000.0)+0.08;
    if(dc<=0||generate_canonical<double,53>(rng)<exp(-dc/T)){swap(A[i],A[j]);c+=dc;local=min(local,c);}else{for(int l:inc[y])--occ[l];for(int l:inc[x])++occ[l];}
   }
   cerr<<"K "<<K<<" rep "<<rep<<" best violations "<<local<<"\n";
   if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>30 && K>40)break;
  }
 }
}
