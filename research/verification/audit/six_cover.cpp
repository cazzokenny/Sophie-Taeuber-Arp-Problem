// Standalone count on directed separations. Input is extracted from terminal
// theorem types by six.py. No decision-tree records or LP software are used.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
#include <cassert>
using namespace std;
static_assert(sizeof(uint64_t)>=8);
#ifdef NDEBUG
#error Enable assertions
#endif
constexpr int N=7776, S=16807;
using Bits=bitset<N>;
Bits table[S];
unordered_map<int,vector<int>> suffixes;
int lo[15],hi[15],slot[6][6],seven[11];
int direction[5][5];
uint64_t covered=0,orbits=0,words=0,openCount=0;
vector<array<int,5>> permutations;
using Word = array<int,15>;
map<Word,int> missing;
void inspect(){
 // The first edge is zero. Each permutation and sign has exactly
 // one rotation with that property. Count the stabilizer explicitly.
 int stabilizer=0;
 for(auto &p:permutations){
  int off=direction[p[0]][p[1]];
  for(int s:{1,-1}){
   bool fixed=true;
   for(int t=1;t<10;t++){
    int i=lo[t],j=hi[t];
    int d=(s*(direction[p[i]][p[j]]-off)+6)%6;
    if(d<direction[i][j])return;
    if(d>direction[i][j]){fixed=false;break;}
   }
   if(fixed)++stabilizer;
  }
 }
 assert(stabilizer>0 && 1440%stabilizer==0);
 uint64_t size=1440/stabilizer;
 words+=size*N; ++orbits;
 Bits good;
 int code[1024]={};
 for(unsigned m=0;m<1024;m++){
  if(m){
    int i=__builtin_ctz(m);
    code[m]=code[m&(m-1)]+seven[i]*(1+direction[lo[i]][hi[i]]);
  }
  auto it=suffixes.find(code[m]);
  if(it!=suffixes.end()){
   for(int q:it->second)good|=table[q];
   if(good.all())break;
  }
 }
 covered+=size*good.count();
 if(!good.all()){
    for(int n=0;n<N;++n)if(!good.test(n)){
        Word w{};int x=n;
        for(int t=0;t<10;++t)w[t]=direction[lo[t]][hi[t]];
        for(int t=10;t<15;++t){w[t]=x%6;x/=6;}
        missing.emplace(w,size);
    }
    openCount+=N-good.count();
 }
}
void prefix(int t){
 if(t==10){inspect();return;}
 for(int d=0;d<(t==0?1:6);d++){
   direction[lo[t]][hi[t]]=d;
   direction[hi[t]][lo[t]]=(d+3)%6;
   prefix(t+1);
 }
}

// Independent second pass. Preserve vertex 5 and minimize the prefix
// lexicographically. Every suffix of a minimal prefix was actually tested.
Word representative(const Word &w){
 int d[5][5];
 for(int t=0;t<10;t++){
   int i=lo[t],j=hi[t];d[i][j]=w[t];d[j][i]=(w[t]+3)%6;
 }
 Word best=w;
 for(auto &p:permutations)for(int sign:{1,-1}){
   int off=d[p[0]][p[1]];
   int k=0;
   for(;k<10;k++){
      int x=(6+sign*(d[p[lo[k]]][p[hi[k]]]-off))%6;
      if(x!=best[k]){
          if(x<best[k]){
            for(int t=k;t<10;t++)best[t]=(6+sign*(d[p[lo[t]]][p[hi[t]]]-off))%6;
            for(int t=10;t<15;t++)best[t]=(6+sign*(w[10+p[t-10]]-off))%6;
          }
          break;
      }
   }
 }
 return best;
}
bool consequence(Word w){
 // Two consecutive comparisons in direction d imply the endpoint
 // comparison in d. Any replacement leaving the outstanding set suffices.
 int d[6][6]={};
 for(int t=0;t<15;t++){
    d[lo[t]][hi[t]]=w[t];d[hi[t]][lo[t]]=(w[t]+3)%6;
 }
 for(int t=14;t>=0;t--){
    int i=lo[t],j=hi[t],old=w[t];
    for(int k=0;k<6;k++)if(k!=i&&k!=j&&d[i][k]==d[k][j]&&old!=d[i][k]){
       w[t]=d[i][k];
       if(!missing.count(t>=10?w:representative(w)))return true;
       w[t]=old;
    }
 }
 return false;
}
int main(){
 seven[0]=1;
 for(int i=1;i<=10;++i)seven[i]=7*seven[i-1];
 int e=0;
 for(int j=1;j<6;j++)for(int i=0;i<j;i++){
    lo[e]=i;hi[e]=j;slot[i][j]=slot[j][i]=e++;
 }
 for(int u=0;u<N;u++)for(int mask=0;mask<32;mask++){
   int x=u,s=0;
   for(int j=0;j<5;j++,x/=6)if((mask>>j)&1)s+=seven[j]*(x%6+1);
   table[s].set(u);
 }
 array<int,5> p5{0,1,2,3,4};
 do{permutations.push_back(p5);}while(next_permutation(p5.begin(),p5.end()));
 suffixes.reserve(1700000);
 string pat;
 unsigned lines=0;
 while(cin>>pat){
   assert(pat.size()==15); ++lines;
   array<int,6> p{0,1,2,3,4,5};
   do{
    for(int r=0;r<6;r++)for(int s:{1,-1}){
     int a=0,b=0;
     for(int k=0;k<15;k++)if(pat[k]!='.'){
       int i=p[lo[k]],j=p[hi[k]],t=slot[i][j];
       int d=(6+s*(pat[k]-'0')+r+3*(i>j))%6+1;
       if(t<10)a+=seven[t]*d;else b+=seven[t-10]*d;
     }
     suffixes[a].push_back(b);
    }
   }while(next_permutation(p.begin(),p.end()));
 }
 cout<<"Terminal patterns "<<lines<<". Prefix keys "<<suffixes.size()<<".\n"<<flush;
 prefix(0);
 cout<<"Five-vertex prefix orbits "<<orbits<<". Suffixes per prefix "<<N<<".\n"
     <<"Labelled assignments "<<words<<". Directly covered "<<covered<<". Representatives left for transitivity "<<openCount<<".\n"<<flush;
 assert(words==470184984576ULL);
 int round=0;
 while(!missing.empty()){
   vector<Word> solved;
   for(auto &a:missing)if(consequence(a.first))solved.push_back(a.first);
   if(solved.empty())break;
   for(auto &w:solved){covered+=missing.at(w);missing.erase(w);}
   cout<<"Transitivity round "<<++round<<" removed "<<solved.size()<<" representatives. Remaining "<<missing.size()<<".\n"<<flush;
 }
 cout<<"Total covered "<<covered<<" of "<<words<<".\n";
 if(!missing.empty()){for(int a:missing.begin()->first)cerr<<a;cerr<<"\n";}
 return covered==words && missing.empty()?0:1;
}
