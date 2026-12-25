// Independent reproduction of Lemma 4.3. See verify-balanced-cores.py.
// Prepared with OpenAI Codex for the deposit. C++17, GCC or Clang.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct Graph {
    int adj[14] = {};
    void edge(int u, int v) { adj[u] |= 1<<v; adj[v] |= 1<<u; }
    bool path(int last, int rest) const {
        if (!rest) return true;
        for (int s=adj[last]&rest; s; s&=s-1)
            if (path(__builtin_ctz(s), rest ^ (s & -s))) return true;
        return false;
    }
    bool spanning6() const {
        // A spanning path has one endpoint in each part.
        for(int v=0; v<6; ++v) if(path(v,4095^(1<<v))) return true;
        return false;
    }
    bool forest(int set) const {
        while(set) {
            int s=set;
            for(;s;s&=s-1) {
                int t=adj[__builtin_ctz(s)]&set;
                if (!(t&(t-1))) break;
            }
            if(!s) return false;
            set ^= s&-s;
        }
        return true;
    }
    bool relevant7() const {
        int seen=1, queue=1;
        while(queue) {
            int ext=adj[__builtin_ctz(queue)]&~seen;
            seen|=ext;
            queue=(queue&(queue-1))|ext;
        }
        if(seen!=16383) return false;
        for(int i=0;i<7;++i) for(int j=7;j<14;++j)
            if(!(adj[i]&(1<<j)) && __builtin_popcount(adj[i])+__builtin_popcount(adj[j])>6)
                return false;
        return true;
    }
};

int main(int argc, char **argv) {
    // Inputs: part size, universal rows, universal columns. Read graph6 from stdin.
    if(argc!=4) return 2;
    int m=atoi(argv[1]), a=atoi(argv[2]), b=atoi(argv[3]);
    if(!((m==6 && a==0 && b==0) || (m==7 && a>=0 && a<=4 && b>=0 && b<=4))) return 2;
    int r=m-a, c=m-b, n=r+c, generated=0, tested=0;
    int masks[1100], len=0;
    for(int s=0;s<(1<<(2*m));++s)
        if(__builtin_popcount(s)==m+3) masks[len++]=s;
    char buf[64];
    while(fgets(buf,sizeof buf,stdin)) {
        if(buf[0]-63!=n || int(strcspn(buf,"\r\n"))!=1+(n*(n-1)+11)/12) return 3;
        ++generated;
        Graph g;
        for(int j=0;j<c;++j) for(int i=0;i<r;++i) {
            int k=(r+j)*(r+j-1)/2+i;
            if((buf[1+k/6]-63)&(32>>(k%6))) g.edge(i,m+j);
        }
        for(int i=0;i<m;++i) for(int j=0;j<m;++j)
            if(i>=r || j>=c) g.edge(i,m+j);
        if(m==7 && !g.relevant7()) continue;
        ++tested;
        if(m==6 && g.spanning6()) continue;
        int k=0;
        while(k<len && !g.forest(masks[k])) ++k;
        if(k==len) {
            fprintf(stderr,"Failed m=%d a=%d b=%d graph6=%s",m,a,b,buf);
            return 1;
        }
    }
    printf("%d %d\n",generated,tested);
    return ferror(stdin)?3:0;
}
