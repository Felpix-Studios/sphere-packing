#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using Costs = std::array<int, 3>;
constexpr int size = 22;
constexpr int all = (1 << size) - 1;
constexpr long long common = 5354228880LL;
std::array<int,size+1> floors, prefix;
std::array<int,size> degree;
std::array<Costs,size> costs;
int edges, wedges, allowance;
long long generated, discarded, exposed, rows;

int pairs(int count) { return count * (count-1)/2; }
int bits(int mask) { return __builtin_popcount(static_cast<unsigned>(mask)); }

bool incompatible() {
    std::array<int,size> required{}, impossible{};
    for (int left=0; left<size; ++left) {
        for (int right=left+1; right<size; ++right) {
            int members=2, total=degree[left]+degree[right];
            bool forced=false;
            for (int next=0;; ++next) {
                int deficit=pairs(members)-total+edges-floors[size-members];
                if (deficit<0) return true;
                if (deficit==0) forced=true;
                if (next==size) break;
                if (next!=left && next!=right) { ++members; total+=degree[next]; }
            }
            if (forced) { required[left] |= 1<<right; required[right] |= 1<<left; }
        }
    }
    bool changed=true;
    while (changed) {
        changed=false;
        for (int vertex=0;vertex<size;++vertex) {
            if (required[vertex]&impossible[vertex]) return true;
            int undecided=all & ~(required[vertex]|impossible[vertex]|(1<<vertex));
            int needed=degree[vertex]-bits(required[vertex]);
            if (needed<0 || needed>bits(undecided)) return true;
            if (undecided && (needed==0 || needed==bits(undecided))) {
                auto &matrix=needed==0 ? impossible:required;
                matrix[vertex]|=undecided;
                for (int index=0;index<size;++index) if (undecided & (1<<index)) matrix[index]|=1<<vertex;
                changed=true;
            }
        }
        int triangle_incidence=0;
        for (int left=0;left<size;++left) for (int right=left+1;right<size;++right) {
            if (required[left]&(1<<right)) triangle_incidence+=bits(required[left]&required[right]);
            int subset=(1<<left)|(1<<right), total=degree[left]+degree[right];
            int absent=(impossible[left]>>right)&1;
            for (int next=0;next<=size;++next) {
                int count=bits(subset), capacity=pairs(count)-absent;
                int demand=total-edges+floors[size-count];
                if (demand>capacity) return true;
                if (demand==capacity && count>2 && absent) {
                    for (int vertex=0;vertex<size;++vertex) if (subset&(1<<vertex)) {
                        int add=subset & ~(impossible[vertex]|required[vertex]|(1<<vertex));
                        if (add) { required[vertex]|=add; changed=true; }
                    }
                }
                if (next==size) break;
                if (!(subset & (1<<next))) { absent+=bits(impossible[next]&subset); total+=degree[next]; subset|=1<<next; }
            }
        }
        if (triangle_incidence>3*allowance) return true;
    }
    return false;
}

void enumerate(int offset, int top, int sum, int moment, long long inverse_left, Costs room) {
    int left=size-offset;
    if (sum<0 || moment<0 || inverse_left<0 || *std::min_element(room.begin(),room.end())<0) return;
    if (!left) {
        if (sum || moment) return;
        ++generated;
        if (incompatible()) { ++discarded; return; }
        ++exposed;
        std::cout<<"P "<<edges<<' '<<wedges<<' '<<allowance;
        for (int value: degree) std::cout<<' '<<value;
        std::cout<<'\n';
        return;
    }
    if (sum>left*top) return;
    int low=sum/left, extra=sum%left;
    if (moment < left*pairs(low)+extra*low || inverse_left<(left-extra)*(common/(low+1))+extra*(common/(low+2))) return;
    if (top && moment>(sum/top)*pairs(top)+pairs(sum%top)) return;
    int highest=std::min({top,sum,prefix[offset+1]-(2*edges-sum)});
    for (int next=(sum+left-1)/left; next<=highest; ++next) {
        if (costs[next][0]<0) continue;
        Costs after=room;
        for (int col=0; col<3; ++col) after[col]-=costs[next][col];
        degree[offset]=next;
        enumerate(offset+1,next,sum-next,moment-pairs(next),inverse_left-common/(next+1),after);
    }
}

int main() {
    for(int count=1;count<=size;++count) if (common%count) throw std::runtime_error("invalid reciprocal denominator");
    for(auto &value:floors) if(!(std::cin>>value)) throw std::runtime_error("missing hereditary floor");
    int maximum;
    while (std::cin>>edges>>wedges>>allowance>>maximum) {
        if (maximum<0 || maximum>=size || edges<0 || wedges<0 || allowance<0) throw std::runtime_error("bad row");
        for(int item=0;item<=maximum;++item) for(auto &cost:costs[item]) if(!(std::cin>>cost)) throw std::runtime_error("bad cost");
        for(int count=0;count<=size;++count) prefix[count]=edges-floors[size-count]+pairs(count);
        Costs budget={(size-3)*allowance,(size-2)*edges-2*wedges+3*allowance,3*allowance};
        ++rows;
        enumerate(0,maximum,2*edges,wedges,5*common,budget);
    }
    if(!std::cin.eof()) throw std::runtime_error("unread row");
    std::cout<<"DONE "<<rows<<' '<<generated<<' '<<discarded<<' '<<exposed<<'\n';
    return 0;
}
