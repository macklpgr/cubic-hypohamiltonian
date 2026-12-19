// Look for a smaller replacement of one 34-vertex half, by subdividing
// four distinct edges of a cubic graph. Each short cycle dictates how
// many subdivisions it needs. Then rule out traversals forbidden in the
// original half by closing paths with prescribed new edges and checking
// for a Hamiltonian cycle that contains them.
#define LIBONLY
#include "contractions.cpp"
struct Half{
 Core a;
 vector<M> constraints;
 long long visited=0, accepted=0,hits=0;
 Half(string s):a(s){for(int i=0;i<a.n;i++)cycles(i,i,bit(i),0);
  sort(constraints.begin(),constraints.end(),[](M u,M v){return pc(u)<pc(v)||(pc(u)==pc(v)&&u<v);});
  constraints.erase(unique(constraints.begin(),constraints.end()),constraints.end());
 }
 void cycles(int root,int v,M path,M edges){
   if(pc(path)>2&&(a.A[v]&bit(root))){
     constraints.push_back(edges|(a.E[v]&a.E[root]));return;
   }
   if(pc(path)==7)return;
   each(w,a.A[v]&~path&~(bit(root+1)-1))cycles(root,w,path|bit(w),edges|(a.E[v]&a.E[w]));
 }
 void insert(int u,int v){
   int e=a.m++; a.A[u]|=bit(v);a.A[v]|=bit(u);a.E[u]|=bit(e);a.E[v]|=bit(e);a.ends[e]=bit(u)|bit(v);a.edge[e]={u,v};
 }
 void remove(int e){
   auto [u,v]=a.edge[e];a.A[u]&=~bit(v);a.A[v]&=~bit(u);a.E[u]&=~bit(e);a.E[v]&=~bit(e);
 }
 bool ham(M togo,M exc,M restricted){
   if(!togo)return a.connect(exc,a.all)==a.all;
   int x=-1,t=4;
   each(v,togo){
     int s=pc(a.A[v]&togo);
     if(s<t){t=s;x=v;if(s<2)break;}
   }
   each(e,a.E[x]&~restricted)if((a.ends[e]&togo)==a.ends[e])
     if(ham(togo^a.ends[e],exc|bit(e),restricted))return true;
   return false;
 }
 void check(M F){
   int n=a.n,m=a.m;
   each(e,F){
     auto [u,v]=a.edge[e];
     int k=a.n++; remove(e);insert(u,k);insert(v,k);
   }
   a.all=bit(a.n)-1;
   int f=a.m;
   for(int k=n+1;k<n+4;k++){
     int u=n+1+(k-n)%3,v=n+1+(k-n+1)%3;
     insert(n,k);insert(u,v);
     bool cross=ham(a.all,0,bit(f)|bit(f+1));
     remove(--a.m);remove(--a.m);
     if(cross)continue;
     for(int s=0;s<2;s++){
      if(s)swap(u,v);
      insert(n,u);
      bool bad=ham(a.all^bit(k)^bit(v),0,bit(f));
      remove(--a.m);
      if(bad)continue;
      insert(k,v);bad=ham(a.all^bit(n)^bit(u),0,bit(f));remove(--a.m);
      if(bad)continue;
      hits++; if(hits==1){cout<<"possible "<<a.name<<" marks";each(e,F)cout<<" "<<e;cout<<" labels "<<n<<" "<<k<<" "<<u<<" "<<v<<endl;}
     }
   }
   while(a.m>m)remove(--a.m);
   each(e,F){
     auto [u,v]=a.edge[e];a.A[u]|=bit(v);a.A[v]|=bit(u);a.E[u]|=bit(e);a.E[v]|=bit(e);
   }
   a.n=n;a.all=bit(n)-1;
 }
 void search(M F,M left){
   visited++;
   int t=4-pc(F);
   M pick=left;int mn=100;
   for(M e:constraints){
     int need=8-pc(e)-pc(e&F);
     if(need>0){
       M avail=e&left;
       int s=pc(avail);
       if(need>t||s<need)return;
       if(s-need<mn){
         mn=s-need;pick=avail;
       }
     }
   }
   if(t==0){accepted++;check(F);return;}
   each(e,pick){left^=bit(e);search(F|bit(e),left);}
 }
};
int main(int argc,char**argv){
 for(int i=1;i<argc;i++){
   ifstream fin(argv[i]);string s;long long n=0,vis=0,ok=0,hits=0;
   while(fin>>s){
     Half H(s);H.search(0,H.a.available);n++;
     vis+=H.visited;ok+=H.accepted;hits+=H.hits;
     if(n%5000==0)cout<<argv[i]<<" tested "<<n<<" visits "<<vis<<" admissible "<<ok<<" hits "<<hits<<endl;
   }
   cout<<argv[i]<<" total "<<n<<" visits "<<vis<<" admissible "<<ok<<" hits "<<hits<<endl;
 }
}
