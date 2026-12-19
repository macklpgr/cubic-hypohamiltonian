// Produce a text certificate. Only verify.py needs to be trusted.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using Edge = pair<int,int>;
using Label = signed char;
using State = vector<Label>; // {-1,0,+1}: absent, unknown, present
vector<Edge> edges;
vector<vector<int>> inc;
vector<int> proof, cycle;
int n;
int other(int v, int e) { return edges[e].first ^ edges[e].second ^ v; }
bool solve(State s, int deleted) {
    auto reject = [&] { if (deleted < 0) proof.push_back(0); return false; };
    int branch = -1, best = -1;
    bool repeat;
    do {
        repeat=false;
        for(int v=0;v<n;++v) if(v!=deleted){
            int p=0,m=0;
            for (int e : inc[v]) { p += (s[e]==1); m += (s[e]==-1); }
            if (p>2 || m>1) return reject();
            if (p==2 || m==1) for(int e:inc[v]) if(!s[e]){
                s[e]=(p==2 ? -1 : 1);
                repeat=true;
            }
        }
    } while(repeat);
    // Test connectivity after forbidding absent edges.
    vector<int> visit{int(deleted==0)};
    vector<bool> seen(n);
    seen[visit[0]]=true;
    for(size_t i=0;i<visit.size();++i){
        int v=visit[i];
        for(int e:inc[v]) if(s[e]!=-1){
            int w=other(v,e);
            if(!seen[w]) { visit.push_back(w); seen[w]=true; }
        }
    }
    if ((int)visit.size()!=n-(deleted>=0)) return reject();
    vector<int> weight(n,0);
    for(int v=0;v<n;++v) for(int e:inc[v]) weight[v]+=(s[e]==1);
    for(int e=0;e<(int)s.size();++e) if(!s[e]){
        auto [x,y]=edges[e];
        int score=10*(weight[x]+weight[y]);
        for(int v:{x,y}) for(int j:inc[v]) if(!s[j]) score+=weight[other(v,j)];
        if(score>best){ branch=e; best=score; }
    }
    if(branch<0){
        int v=(deleted==0), u=-1;
        do {
            cycle.push_back(v);
            for(int e:inc[v]) if(s[e]==1 && other(v,e)!=u){
                u=v; v=other(v,e); break;
            }
        } while(v!=cycle.front());
        return true;
    }
    if(deleted<0) proof.push_back(branch+1);
    for(int value:{-1,1}){
        s[branch]=value;
        if(solve(s,deleted)) return true;
    }
    return false;
}
int main(int argc,char**argv){
    if(argc!=2){ cerr<<"Usage: ./certify graph.edges > graph.cert\n"; return 2; }
    ifstream f(argv[1]);
    set<Edge> distinct;
    int x,y;
    while(f>>x){
        if (!(f>>y) || min(x,y)<0 || x==y || !distinct.insert(minmax(x,y)).second) return 2;
        n=max(n,max(x,y)+1); edges.emplace_back(x,y);
    }
    if(!f.eof() || n<4 || 2*edges.size()!=3U*n) return 2;
    inc.resize(n);
    for(int i=0;i<(int)edges.size();++i) for(int v:{edges[i].first,edges[i].second}) inc[v].push_back(i);
    for(auto& a:inc) if(a.size()!=3) return 2;
    vector<vector<int>> cycles;
    for(int d=-1;d<n;++d) {
        cycle.clear();
        State s(edges.size());
        if (d>=0) for(int e:inc[d]) s[e]=-1;
        if (solve(s,d)){
            if(d<0){
                cerr<<"Hamiltonian";
                for(int v:cycle) cerr<<" "<<v;
                cerr<<"\n"; return 1;
            }
            cycles.push_back(cycle);
        } else if(d>=0){
            cerr<<"No cycle after deleting "<<d<<"\n"; return 1;
        }
    }
    for(auto& c:cycles) for(int v:c) cout<<v<<(v==c.back()?"\n":" ");
    for(int b:proof) cout<<b<<" ";
    cout<<"\n";
    cerr<<"Emitted "<<n<<" cycles and "<<(proof.size()+1)/2<<" contradiction leaves\n";
}
