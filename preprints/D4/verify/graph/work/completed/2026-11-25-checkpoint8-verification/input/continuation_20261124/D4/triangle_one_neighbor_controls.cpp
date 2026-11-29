#ifdef NDEBUG
#error "Assertions must remain enabled"
#endif
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
int main(){
  constexpr int n=6; vector<pair<int,int>> edges;
  for(int a=0;a<n;++a)for(int b=a+1;b<n;++b)edges.push_back({a,b});
  long long vertex_checks=0,neighbor_checks=0,equality_checks=0;
  for(unsigned mask=0;mask<(1u<<edges.size());++mask){
    array<unsigned,n> adj{};array<uint32_t,n> triangles{};
    for(unsigned i=0;i<edges.size();++i)if(mask>>i&1){auto[a,b]=edges[i];adj[a]|=1u<<b;adj[b]|=1u<<a;}
    unsigned tid=0;
    for(int a=0;a<n;++a)for(int b=a+1;b<n;++b)for(int c=b+1;c<n;++c){
      if((adj[a]>>b&1)&&(adj[a]>>c&1)&&(adj[b]>>c&1))for(int v:{a,b,c})triangles[v]|=1u<<tid;
      ++tid;
    }
    unsigned bearing=0;for(int v=0;v<n;++v)if(triangles[v])bearing|=1u<<v;
    for(int v=0;v<n;++v)if(__builtin_popcount(triangles[v])==1){
      ++vertex_checks;unsigned neighbors=adj[v]&bearing;int h=__builtin_popcount(neighbors);
      uint32_t hit=triangles[v];for(int u=0;u<n;++u)if(adj[v]>>u&1)hit|=triangles[u];
      int C=__builtin_popcount(hit);
      for(int w=0;w<n;++w)if(neighbors>>w&1){
        int lower=__builtin_popcount(triangles[w])+h-2;assert(lower<=C);++neighbor_checks;
        if(lower==C)++equality_checks;
      }
    }
  }
  cout<<"{\"status\":\"EXACT_TRIANGLE_ONE_NEIGHBOR_CONTROLS_PASS\",\"graphs\":32768,\"vertex_checks\":"<<vertex_checks<<",\"neighbor_checks\":"<<neighbor_checks<<",\"equality_checks\":"<<equality_checks<<"}\n";
}
