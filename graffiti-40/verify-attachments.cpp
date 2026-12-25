// Independent check of Lemma 4.4, prepared with OpenAI Codex for the deposit.
// Compile with g++ -O3 -std=c++17 verify-attachments.cpp -o attachments
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int n, a, b, x, full, limit, rows, cols;
int bases, nodes, paths, forests;
int ends[1<<14];  // memoised for one graph at a time
int first(int s) { return __builtin_ctz((unsigned)s); }
int pop(int s) { return __builtin_popcount((unsigned)s); }
int row(int i) { return 2*i; }
int col(int i) { return i<a ? 2*i+1 : a+i; }

struct Graph {
    int adj[14]={};
    void add(int i,int j) {adj[i]|=1<<j; adj[j]|=1<<i;}
    // Quick positive test: a sufficiently long path plus singleton paths.
    bool long_path(int i,int rest) const {
        if (pop(rest)<limit) return true;
        for(int s=adj[i]&rest;s;s&=s-1)
            if(long_path(first(s),rest^(s&-s))) return true;
        return false;
    }
    int endpoints(int set) const {
        int &result=ends[set];
        if(result!=-1) return result;
        if(pop(set)==1) return result=set;
        result=0;
        for(int s=set;s;s&=s-1) {
            int v=first(s);
            if(adj[v]&endpoints(set^(1<<v))) result|=1<<v;
        }
        return result;
    }
    bool partition(int set,int k) const {
        if(endpoints(set)) return true;
        if(k==1) return false;
        // Put the lowest vertex into the first block to avoid reordering blocks.
        int bit=set&-set;
        for(int s=(set-1)&set;s;s=(s-1)&set)
            if((s&bit) && endpoints(s) && partition(set^s,k-1)) return true;
        return false;
    }
    bool cover() const {
        for(int i=0;i<n;++i) if(long_path(i,full^(1<<i))) return true;
        if(limit==1) return false;
        memset(ends,-1,sizeof(int)*(full+1));
        return partition(full,limit);
    }
    int forest() const {
        for(int s=1;s<=full;++s) if(pop(s)==n-5) {
            int t=s;
            while(t) {
                int u=t;
                for(;u;u&=u-1) if(pop(adj[first(u)]&t)<=1) break;
                if(!u) break;
                t^=u&-u;
            }
            if(!t) return s;
        }
        return 0;
    }
    void check() const {
        ++nodes;
        if(cover()) {++paths; return;}
        // All counterexamples extending this graph must be contained in upper.
        Graph upper=*this;
        for(int i=0;i<x;++i) for(int j=i+1;j<n;++j) {
            if(j<x && ((rows>>i)&1)==((rows>>j)&1)) continue;
            if(adj[i]&(1<<j)) continue;
            Graph next=*this;
            next.add(i,j);
            if(!next.cover()) upper.add(i,j);
        }
        if(upper.forest()) {++forests; return;}
        int f=forest();
        if(!f) {
            fprintf(stderr,"Counterexample, adjacency masks:");
            for(int i=0;i<n;++i) fprintf(stderr," %x",adj[i]);
            fprintf(stderr,"\n"); exit(1);
        }
        // Every bad completion has to destroy this particular induced forest.
        int branches=0;
        for(int i=0;i<n;++i) if((f>>i)&1)
            for(int j=i+1;j<n;++j) if((f & upper.adj[i] & ~adj[i])&(1<<j)) {
                Graph next=*this;
                next.add(i,j);
                ++branches;
                next.check();
            }
        if(!branches) exit(2);
    }
    void run() const { ++bases; check(); }
};

Graph cycle(int aa,int bb,int o) {
    a=aa; b=bb; x=a+b; n=x+o; full=(1<<n)-1; limit=n-13+o;
    bases=nodes=paths=forests=rows=cols=0;
    Graph g;
    for(int i=0;i<a;++i) {
        rows|=1<<row(i);
        g.add(row(i),col(i));
        g.add(col(i),row((i+1)%a));
    }
    for(int j=0;j<b;++j) cols|=1<<col(j);
    return g;
}

void report(int expected) {
    printf("(%d,%d,%d) %d %d %d %d %d\n",a,b,n-x,bases,nodes,paths,forests,nodes-paths-forests);
    if(bases!=expected) exit(3);
}

void first_family(int size,int expected) {
    Graph base=cycle(5,size,2);
    if(b>5) base.add(col(5),row(0));
    for(int i=0;i<b;++i) for(int j=i+1;j<b;++j)
    for(int r=0;r<a;++r) for(int s=r+(b==5);s<a;++s)
    for(int t=0;t<(b==7?a:1);++t) {
        Graph g=base;
        for(int u=x;u<x+2;++u) {g.add(u,col(i));g.add(u,col(j));}
        g.add(x,row(r));g.add(x+1,row(s));
        if(b==5) {g.add(x+1,row(r));g.add(x,row(s));}
        if(b==7) g.add(col(6),row(t));
        g.run();
    }
    report(expected);
}

bool valid(int *m,int edge) {
    return pop(m[0]&m[1])>=2-edge && pop(m[0]&m[2])>=2 && pop(m[1]&m[2])>=2;
}
bool minimal(int *m,int edge) {
    if(!valid(m,edge)) return false;
    for(int u=0;u<3;++u) for(int s=m[u];s;s&=s-1) {
        m[u]^=s&-s;
        bool redundant=valid(m,edge);
        m[u]^=s&-s;
        if(redundant) return false;
    }
    return true;
}

void second_family(bool outside_pair) {
    Graph base=cycle(4,5,3);
    for(int edge=0;edge<2;++edge)
    for(int i=0;i<32;++i) for(int j=0;j<32;++j) for(int k=0;k<32;++k) {
        int m[3]={i,j,k};
        if(!minimal(m,edge)) continue;
        Graph h=base;
        if(edge) h.add(x,x+1);
        for(int u=0;u<3;++u) for(int s=m[u];s;s&=s-1) h.add(x+u,col(first(s)));
        for(int t=0;t<64;++t) for(int p=0;p<(outside_pair?3:1);++p) {
            Graph g=h;
            for(int u=0;u<3;++u) g.add(x+u,row((t>>(2*u))&3));
            if(outside_pair) {
                for(int u=0;u<3;++u) if(u!=p) g.add(col(4),x+u);
            } else g.add(col(4),row(0));
            g.run();
        }
    }
    report(outside_pair?44160:14720);
}
int main() {
    puts("(a,b,o) bases nodes paths forests branching");
    first_family(5,100); first_family(6,225); first_family(7,1575);
    second_family(true); second_family(false);
    puts("All bases certified.");
}
