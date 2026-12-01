// First-hit propagation of cell and ordered pair counts. Input is prepared
// by observed_pairs.py; all arithmetic carrying probability mass rounds down.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <stdexcept>
#include <vector>
using U = std::uint64_t;
using Row = std::vector<U>;
using Counts = std::vector<int>;
enum Relation { SAME, ANCESTOR, DESCENDANT, INCOMPARABLE };

struct Layout {
    int k, depth;
    int single(int i, int d) const { return 1 + i*(depth+1) + d; }
    int pair(int i, int j, int rel, int s) const {
        return single(k,0) + (((i*k+j)*4+rel)*(depth+1)+s);
    }
    int width() const { return pair(k,0,0,0); }
    int cap(int s) const { return std::min(depth, s); }
};

U share(U value, U rate, U total) {
    // The wrapper bounds rate and total. Use exact double-width products.
    return rate == total ? value : static_cast<U>((static_cast<__uint128_t>(value)*rate)/total);
}

struct Edge {
    int destination, kind;
    U rate;
    bool birth;
};
struct State {
    Counts z;
    U total = 0;
    std::vector<Edge> moves;
};

int main() {
    int n, steps, k, depth, root, bits;
    if (!(std::cin >> n >> steps >> k >> depth >> root >> bits)) return 1;
    Row clone(k), death(k);
    std::vector<Row> marked(k, Row(k));
    for (int i=0; i<k; ++i) {
        std::cin >> clone[i] >> death[i];
        for (U &v : marked[i]) std::cin >> v;
    }
    const U scale = U(1) << bits;
    const Layout g{k,depth};
    // -1 denotes extinction; -2 denotes first hit. Build reachable count
    // vectors without any clone-tree labels.
    Counts origin(k,0);
    origin[root]=1;
    std::map<Counts,int> index{{origin,0}};
    std::vector<State> states{{origin,0,{}}};
    for (std::size_t h=0; h<states.size(); ++h) {
        const Counts z=states[h].z;
        int size=0;
        Row birth(k,0);
        for (int i=0; i<k; ++i) {
            size+=z[i];
            birth[i]+=z[i]*clone[i];
            for (int j=0; j<k; ++j) birth[j]+=z[i]*marked[i][j];
        }
        for (int j=0; j<k; ++j) {
            for (int up=0; up<=1; ++up) {
                U rate=up ? birth[j] : z[j]*death[j];
                if (!rate) continue;
                int newsize=size+(up ? 1 : -1);
                int dest=-1;
                if (newsize==n) dest=-2;
                else if (newsize>0) {
                    Counts target=z;
                    target[j]+=up ? 1 : -1;
                    auto [pos, fresh]=index.emplace(target,static_cast<int>(states.size()));
                    dest=pos->second;
                    if (fresh) states.push_back({target,0,{}});
                }
                states[h].moves.push_back({dest,j,rate,static_cast<bool>(up)});
                states[h].total+=rate;
            }
        }
    }
    using Table = std::vector<Row>;
    Table active(states.size());
    active[0].assign(g.width(),0);
    active[0][0]=active[0][g.single(root,0)]=scale;
    Row hit(g.width(),0);
    U fail=0;
    std::size_t peak=1;
    const int reverse[4]={SAME,DESCENDANT,ANCESTOR,INCOMPARABLE};
    const int mutated[4]={DESCENDANT,INCOMPARABLE,DESCENDANT,INCOMPARABLE};
    for (int step=0; step<steps; ++step) {
        Table next(states.size());
        std::size_t active_count=0;
        for (std::size_t h=0; h<states.size(); ++h) {
            const Row &row=active[h];
            if (row.empty()) continue;
            ++active_count;
            const auto &st=states[h];
            for (const auto &e: st.moves) {
                if (e.destination==-1) {fail+=share(row[0],e.rate,st.total); continue;}
                Row &out=e.destination==-2 ? hit : next[e.destination];
                if (out.empty()) out.assign(g.width(),0);
                const int child=e.kind;
                out[0]+=share(row[0],e.rate,st.total);
                for (int i=0; i<k; ++i) {
                    if (!st.z[i]) continue;
                    const U single_rate=e.rate-(!e.birth && i==child ? death[child] : 0);
                    for (int d=0; d<=depth; ++d) {
                        int key=g.single(i,d);
                        U w=row[key];
                        if (!w) continue;
                        out[key]+=share(w,single_rate,st.total);
                        if (!e.birth) continue;
                        for (int mark=0; mark<=1; ++mark) {
                            const U per_parent=mark ? marked[i][child] : (i==child ? clone[i] : 0);
                            if (!per_parent) continue;
                            U increment=share(w,per_parent,st.total);
                            out[g.single(child,g.cap(d+mark))]+=increment;
                            // Ordered pairs (newborn,parent) and (parent,newborn).
                            int s=g.cap(2*d+mark);
                            out[g.pair(child,i,mark ? DESCENDANT : SAME,s)]+=increment;
                            out[g.pair(i,child,mark ? ANCESTOR : SAME,s)]+=increment;
                        }
                    }
                    for (int j=0; j<k; ++j) {
                        if (st.z[j] <= (i==j ? 1 : 0)) continue;
                        int lost_parents=(i==child)+(j==child);
                        U pair_rate=e.rate-(e.birth ? 0 : lost_parents*death[child]);
                        for (int rel=0; rel<4; ++rel) {
                            for (int s=0; s<=depth; ++s) {
                                int key=g.pair(i,j,rel,s);
                                U w=row[key];
                                if (!w) continue;
                                out[key]+=share(w,pair_rate,st.total);
                                if (!e.birth) continue;
                                // Mother is the first member; the other ordering
                                // at the source handles the other possible mother.
                                for (int mark=0; mark<=1; ++mark) {
                                    U per_parent=mark ? marked[i][child] : (i==child ? clone[i] : 0);
                                    if (!per_parent) continue;
                                    U increment=share(w,per_parent,st.total);
                                    int newrel=mark ? mutated[rel] : rel;
                                    int z=g.cap(s+mark);
                                    out[g.pair(child,j,newrel,z)]+=increment;
                                    out[g.pair(j,child,reverse[newrel],z)]+=increment;
                                }
                            }
                        }
                    }
                }
            }
        }
        peak=std::max(peak,active_count);
        active.swap(next);
    }
    std::cout<<states.size()<<" "<<peak<<" "<<scale<<" "<<fail<<" "<<hit[0]<<"\n";
    for (int i=0;i<k;++i) for (int j=0;j<k;++j)
        for (int r=0;r<4;++r) for (int s=0;s<=depth;++s) {
            U val=hit[g.pair(i,j,r,s)];
            if (val) std::cout<<i<<" "<<j<<" "<<r<<" "<<s<<" "<<val<<"\n";
        }
}
