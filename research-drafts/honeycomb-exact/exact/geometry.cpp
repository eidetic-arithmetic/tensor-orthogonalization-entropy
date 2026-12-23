// Exact finite lemmas for the fourth tensor power. C++17.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
static void require(bool x) { if(!x) {cerr<<"failed finite lemma\n"; exit(1);} }
using Count=uint64_t;
using V=array<int,16>;
int dot(const V& x,const V& y) {
    int a=0; for(int i=0;i<16;i++) a+=x[i]*y[i]; return a;
}
V gram(V x,int n=16) {
    for(int step=1;step<n;step*=2) {
        V y=x;
        for(int i=0;i<n;i++) x[i]=2*y[i]+y[i^step];
    }
    return x;
}
struct Point {V x,g; int q;};
vector<Point> ball(int d,int B) {
    vector<Point> out;
    if(d==1) {
        for(int i=-B;i<=B;i++) if(i*i<=B) out.push_back({{i},{i},i*i});
        return out;
    }
    auto h=ball(d/2,2*B/3);
    for(const auto& a:h) for(const auto& b:h) {
        if(a.q+b.q>B) continue;
        int q=2*(a.q+b.q+dot(a.g,b.x));
        if(q>B) continue;
        V x=a.x;
        copy_n(b.x.begin(),d/2,x.begin()+d/2);
        V g=gram(x,d);
        require(dot(x,g)==q);
        out.push_back({x,g,q});
    }
    return out;
}
V canon(V x) {
    if(x<V{}) for(int& a:x) a=-a;
    return x;
}
V move_by(V x,int k) {
    if(k<8) {
        int b=1<<(k/2);
        for(int i=0;i<16;i++) if(!(i&b)) {
            if(k%2==0) swap(x[i],x[i+b]);
            else x[i+b]=-x[i]-x[i+b];
        }
    } else {
        int b=1<<(k-8);
        for(int i=0;i<16;i++) if((i&b) && !(i&(2*b))) swap(x[i],x[i+b]);
    }
    return canon(x);
}
using List=vector<int>;
vector<Point> pts;
map<int,List> shell;
vector<array<int,11>> perm;
void setup() {
    map<V,int> index;
    for(auto& p:ball(16,54)) {
        if(p.x<=V{} || (p.q!=16 && p.q!=24 && p.q!=36 && p.q!=54)) continue;
        int i=int(pts.size());
        require(index.emplace(p.x,i).second);
        pts.push_back(p); shell[p.q].push_back(i);
    }
    perm.resize(pts.size());
    for(int n:{16,24,36,54}) {
        vector<bool> seen(pts.size());
        for(int i:shell[n]) for(int k=0;k<11;k++)
            perm[i][k]=index.at(move_by(pts[i].x,k));
        cout<<"shell "<<n<<" "<<shell[n].size()<<" orbits";
        int orbits=0;
        for(int i:shell[n]) if(!seen[i]) {
            orbits++;
            List todo{i}; seen[i]=true;
            for(size_t t=0;t<todo.size();t++)
                for(int j:perm[todo[t]]) if(!seen[j]) {
                    seen[j]=true; todo.push_back(j);
                }
            cout<<" "<<todo.size();
        }
        cout<<"\n";
        if(n==16||n==24) require(orbits==1);
    }
}
bool edge(int i,int j) {return dot(pts[i].g,pts[j].x)==0;}
List neighbors(const List& pool,int i) {
    List a; for(int j:pool) if(edge(i,j)) a.push_back(j); return a;
}
bool divisible(int i,int d) {
    for(int a:pts[i].g) if(a%d) return false;
    return true;
}
int residue(int i) {
    int a=0,b=0;
    for(int x:pts[i].g) {
        require(x%3==0);
        a=3*a+(x/3+300)%3;
        b=3*b+(-x/3+300)%3;
    }
    return min(a,b);
}
int binary_rank(const List& v) {
    int piv[16]={},r=0;
    for(int i:v) {
        int x=0;
        for(int a:pts[i].x) x=x*2+((a%2+2)%2);
        for(int j=15;j>=0;j--) if(x&(1<<j)) {
            if(piv[j]) x^=piv[j];
            else {piv[j]=x;r++;break;}
        }
    }
    return r;
}
// Exact recursion branching on the last selected element of a list.
bool has(List P,int k) {
    if(k==0) return true;
    while(int(P.size())>=k) {
        int x=P.back(); P.pop_back();
        if(has(neighbors(P,x),k-1)) return true;
    }
    return false;
}
int maximum(const List& P) {
    int k=0;
    while(has(P,k+1)) k++;
    return k;
}
void at16() {
    int root=shell.at(16).front();
    List W=neighbors(shell[36],root), F;
    for(int x:neighbors(shell[54],root)) if(divisible(x,9)) F.push_back(x);
    map<int,List> parts;
    for(int x:W) parts[residue(x)].push_back(x);
    int a=maximum(W), b=maximum(parts.at(0)), c=maximum(F);
    for(auto& [id,group]:parts) if(id!=0) {
        List P=parts.at(0); P.insert(P.end(),group.begin(),group.end());
        b=max(b,maximum(P));
    }
    cout<<"at16 max36 "<<a<<" one_line "<<b<<" max54_div9 "<<c<<"\n";
    require(a<=8 && b<=5 && c<=9);
}
List fixed54;
Count rooted7=0, checked6=0;
void at24_extend(List P,List& path) {
    if(path.size()==7) {
        rooted7++;
        require(P.empty());
        List C=fixed54;
        for(int x:path) {
            C=neighbors(C,x);
            if(C.size()<6) return;
        }
        checked6++;
        require(!has(C,6));
        return;
    }
    while(P.size()+path.size()>=7) {
        int x=P.back(); P.pop_back(); path.push_back(x);
        at24_extend(neighbors(P,x),path);
        path.pop_back();
    }
}
void at24() {
    int root=shell.at(24).front();
    fixed54=neighbors(shell[54],root);
    List path;
    at24_extend(neighbors(shell[36],root),path);
    cout<<"at24 seven "<<rooted7<<" tested_six "<<checked6<<" no_eight no_six_extension\n";
    require(rooted7==78372);
}
struct DSU {
    List parent;
    explicit DSU(int n):parent(n,-1){}
    int root(int a) {return parent[a]<0?a:parent[a]=root(parent[a]);}
    void join(int a,int b) {
        a=root(a); b=root(b);
        if(a==b) return;
        if(parent[a]>parent[b]) swap(a,b);
        parent[a]+=parent[b]; parent[b]=a;
    }
};
Count rank4=0;
array<Count,12> ways{};
void extend(List P,List& path) {
    auto k=path.size();
    require(k<=10);
    ways[k]++;
    if(k==10) require(binary_rank(path)>=6);
    if(k==7 && binary_rank(path)<=4) {
        rank4++;
        List C=shell[54];
        for(int x:path) {
            C=neighbors(C,x);
            if(C.size()<7) break;
        }
        require(!has(C,7));
    }
    while(!P.empty()) {
        int x=P.back(); P.pop_back();
        path.push_back(x); extend(neighbors(P,x),path); path.pop_back();
    }
}
void all36() {
    const List& W=shell.at(36);
    int n=int(W.size());
    List pos(pts.size(),-1);
    for(int i=0;i<n;i++) pos[W[i]]=i;
    auto key=[&](int a,int b){
        int i=pos.at(a),j=pos.at(b);
        if(i>j) swap(i,j);
        require(0<=i && i<j);
        return j*(j-1)/2+i;
    };
    DSU sets(n*(n-1)/2);
    for(int i:W) for(int j:W) if(i<j && edge(i,j)) {
        int a=key(i,j);
        for(int k=0;k<11;k++) sets.join(a,key(perm[i][k],perm[j][k]));
    }
    array<Count,12> totals{};
    int orbits=0;
    for(int i:W) for(int j:W) if(i<j && edge(i,j)) {
        int id=key(i,j);
        if(sets.root(id)!=id) continue;
        int mult=-sets.parent[id]; orbits++;
        ways={};
        List path{i,j};
        extend(neighbors(neighbors(W,i),j),path);
        cout<<"edge "<<pos[i]<<" "<<pos[j]<<" "<<mult;
        for(int k=2;k<=10;k++) {
            totals[k]+=ways[k]*mult;
            cout<<" "<<ways[k];
        }
        cout<<"\n";
    }
    cout<<"all36 "<<orbits<<" edge_orbits; rank_le_4_tests "<<rank4<<"\ncounts";
    for(int k=2;k<=10;k++) {
        int d=k*(k-1)/2;
        require(totals[k]%d==0);
        cout<<" "<<totals[k]/d;
    }
    cout<<"\n";
    require(orbits==98 && totals[10]==45ULL*6578496 && rank4>0);
}
int main() {
    setup(); at16(); at24(); all36();
    cout<<"PASS geometry\n";
    return cout ? 0 : 1;
}
