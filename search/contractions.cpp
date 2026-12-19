// Input is graph6 for simple cubic cores of at most 42 vertices.
// Expand a matching F. Any 2-factor H with H union F connected is
// a counterexample to our proposed obstruction, and prunes every superset.
// When H has just two components, forbid each single edge crossing them.
// Branch first on a short cycle with few surviving expansion choices.
#include <algorithm>
#include <fstream>
#include <iostream>
#include <array>
#include <string>
#include <vector>
#include <cassert>
#include <cstdint>
using namespace std;
using M=uint64_t;
int lo(M x){return __builtin_ctzll(x);}
int pc(M x){return __builtin_popcountll(x);}
M bit(int i){return M(1)<<i;}
#define each(e,t) for(M _##e = (t), e; _##e && ((e=lo(_##e)),1); _##e &= _##e-1)
struct Core{
 int n,m;
 M all, A[64]={},E[64]={},ends[64]={},avoid[64]={}, available, forbidden=0;
 pair<int,int> edge[64];
 string name;
 vector<M> shortc;
 int goal=8, budget=63;
 int nodes=0;
 bool ham=false;
 Core(string s):name(s){
   n=s[0]-63;assert(n>=4&&3*n/2<=63);all=bit(n)-1;m=0;
   for(int i=0,k=0;i<n;i++)for(int j=0;j<i;j++,k++)if((s.at(1+k/6)-63)>>(5-k%6)&1){
    edge[m]={j,i};A[i]|=bit(j);A[j]|=bit(i);E[i]|=bit(m);E[j]|=bit(m);ends[m]=bit(i)|bit(j);m++;
   }
   assert(m==3*n/2);available=bit(m)-1;
   for(int i=0;i<n;i++)assert(pc(A[i])==3);
   for(int i=0;i<m;i++)avoid[i]=E[edge[i].first]|E[edge[i].second];
 }
 // If witnesses of deletion exist, the union H U F is a connected spanning graph.
 M connect(M excluded,M vertices){
   M seen=vertices&-vertices,q=seen;
   while(q){
     int v=lo(q);q&=q-1;
     M ext=0;each(e,E[v]&~excluded)ext|=ends[e];
     ext&=~seen&vertices;
     q|=ext;seen|=ext;
   }
   return seen;
 }
 bool factor(M remaining,M excluded,M F,M live,bool collect){
   if(!remaining){
     M seen=connect(excluded&~F,live);
     if(seen==live)return true;
     if(collect){
       M rem=live^seen;
       if(connect(excluded,rem)==rem){
         each(e,excluded) if((ends[e]&seen)&&(ends[e]&rem))forbidden|=bit(e);
       }
     }
     return false;
   }
   int best=-1,k=4;
   each(x,remaining){
     int t=pc(A[x]&remaining);
     if(t<k){k=t;best=x;if(t<2)break;}
   }
   each(e,E[best]) if((ends[e]&remaining)==ends[e])
     if(factor(remaining^ends[e],excluded|bit(e),F,live,collect))return true;
   return false;
 }
 bool merged(M F, int del=-1,bool collect=false){
   M v=del<0?all:all^bit(del);
   return factor(del<0?v:v&~A[del],0,F,v,collect);
 }
 void cycles(int root,int prev,int at,M path){
   if(pc(path)>2&&(A[at]&bit(root))){
     if(prev>=0){M C=0;each(v,path)C|=E[v];shortc.push_back(C);}
     return;
   }
   if(pc(path)>=goal-1)return;
   each(w,A[at]&~path&~(bit(root+1)-1)) cycles(root,at,w,path|bit(w));
 }
 bool visit(M F,M poss){
   nodes++;
   if(pc(F)>budget)return false;
   if(F && merged(F))return false;
   M pick=0;int k=100;
   for(M c:shortc)if(!(c&F)){
     int p=pc(c&poss);
     if(!p)return false;
     if(p<k)k=p,pick=c&poss;
   }
   if(!pick){
     bool ok=true;
     for(int d=0;d<n;d++)if(!merged(F,d)){
       if(!merged(F|poss,d))return false;
       ok=false;break;
     }
     if(ok){
       cout<<"hit "<<goal<<" "<<name<<" F";
       each(e,F)cout<<" "<<edge[e].first<<"-"<<edge[e].second;
       cout<<endl;return true;
     }
     pick=poss;
   }
   each(e,pick){
     poss &= ~bit(e);
     if(visit(F|bit(e),poss&~avoid[e]))return true;
   }
   return false;
 }
 bool solve(int g){
   goal=g;nodes=0;shortc.clear();
   if(ham)return false;
   for(int i=0;i<n;i++)cycles(i,-1,i,bit(i));
   sort(shortc.begin(),shortc.end());
   shortc.erase(unique(shortc.begin(),shortc.end()),shortc.end());
   return visit(0,available&~forbidden);
 }
};
#ifndef LIBONLY
int main(int argc,char**argv){
 for(int i=1;i<argc;i++){
   ifstream input(argv[i]);string s;int count=0, n=0,ham=0,free=0,maxfree=0,total=0,hit=0,nodes=0,reach=0,minmiss=10000;
   while(input>>s){
     Core c(s);count++; n=c.n;
     if((c.ham=c.merged(0,-1,true))){ham++;continue;}
     if(getenv("FLINDERS")){
       bool ok=true;
       for(int d=0;d<c.n;d++)if(!c.merged(c.available,d)){ok=false;break;}
       if(!ok)continue;
     }
     int a=c.m-pc(c.forbidden);
     free+=a>0;maxfree=max(maxfree,a);total+=a;
     if(getenv("MINIMUM")){ 
       for(int budget=0;budget<=(getenv("FLINDERS")?4:6);budget++){
         c.budget=budget;
         bool success=c.solve(8);nodes+=c.nodes;
         if(success){hit++;break;}
       }
     }else{ hit+=c.solve(8);nodes+=c.nodes;}
     int miss=0;
     for(auto cc:c.shortc)if(!(cc&~c.forbidden))miss++;
     reach+=!miss;
     minmiss=min(miss,minmiss);
   }
   cout<<argv[i]<<" cores "<<count<<" ham "<<ham<<" positive "<<free<<" remaining "<<total<<" peak "<<maxfree<<" no-obvious-obstruction "<<reach<<" least-missed "<<minmiss<<" branches "<<nodes<<" success "<<hit<<endl;
 }
}
#endif
