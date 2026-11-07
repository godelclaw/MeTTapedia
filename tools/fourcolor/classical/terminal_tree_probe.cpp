// Discover a minimum terminal tree by subset dynamic programming.
// Input: n m k, k terminal indices, then m undirected edges.
// Output: a JSON tree. An optional output filename receives little-endian
// uint16 bounds, subsequently checked independently by inequalities.
#include <algorithm>
#include <cassert>
#include <fstream>
#include <functional>
#include <iostream>
#include <queue>
#include <set>
#include <vector>

int main(int argc, char **argv) {
  int n, m, k;
  std::cin >> n >> m >> k;
  assert(n > 0 && m >= 0 && k > 0 && k < 16);
  std::vector<std::vector<int>> graph(n);
  std::vector<int> terminals(k);
  for (int &t : terminals) {
    std::cin >> t;
    assert(t >= 0 && t < n);
  }
  for (int i = 0; i < m; ++i) {
    int u, v;
    std::cin >> u >> v;
    assert(u >= 0 && u < n && v >= 0 && v < n && u != v);
    graph[u].push_back(v);
    graph[v].push_back(u);
  }
  assert(std::cin);
  const int masks = 1 << k, infinity = 100000000;
  const std::size_t entries = static_cast<std::size_t>(masks) * n;
  std::vector<int> distance(entries, infinity), kind(entries, -1), argument(entries, -1);
  auto index = [n](int mask, int v) { return static_cast<std::size_t>(mask) * n + v; };
  for (int mask = 1; mask < masks; ++mask) {
    if ((mask & (mask - 1)) == 0) {
      int bit = __builtin_ctz(static_cast<unsigned>(mask));
      distance[index(mask, terminals[bit])] = 0;
      kind[index(mask, terminals[bit])] = 0;
    }
    for (int a = (mask - 1) & mask; a; a = (a - 1) & mask) {
      int b = mask ^ a;
      if (a > b) continue;
      for (int v = 0; v < n; ++v) {
        int bound = distance[index(a,v)] + distance[index(b,v)];
        if (bound < distance[index(mask,v)]) {
          distance[index(mask,v)] = bound;
          kind[index(mask,v)] = 1;
          argument[index(mask,v)] = a;
        }
      }
    }
    using Entry = std::pair<int,int>;
    std::priority_queue<Entry, std::vector<Entry>, std::greater<Entry>> queue;
    for (int v = 0; v < n; ++v)
      if (distance[index(mask,v)] < infinity) queue.emplace(distance[index(mask,v)],v);
    while (!queue.empty()) {
      auto [d,v] = queue.top(); queue.pop();
      if (d != distance[index(mask,v)]) continue;
      for (int w : graph[v]) {
        if (d + 1 < distance[index(mask,w)]) {
          distance[index(mask,w)] = d + 1;
          kind[index(mask,w)] = 2;
          argument[index(mask,w)] = v;
          queue.emplace(d+1,w);
        }
      }
    }
  }
  const int full = masks - 1;
  auto start = distance.begin() + index(full,0);
  int root = std::min_element(start,start+n) - start;
  std::set<std::pair<int,int>> edges;
  std::set<int> vertices;
  std::function<void(int,int)> recover = [&](int mask, int v) {
    vertices.insert(v);
    auto i = index(mask,v);
    if (kind[i] == 0) return;
    if (kind[i] == 1) {
      recover(argument[i],v); recover(mask ^ argument[i],v);
    } else {
      assert(kind[i] == 2);
      int w = argument[i];
      edges.insert(std::minmax(v,w)); recover(mask,w);
    }
  };
  recover(full,root);
  std::cout << "{\"optimum_edges\":" << distance[index(full,root)] << ",\"region\":[";
  bool first = true;
  for (int v : vertices) { if (!first) std::cout << ','; first = false; std::cout << v; }
  std::cout << "],\"edges\":["; first = true;
  for (auto [u,v] : edges) {
    if (!first) std::cout << ',';
    first = false; std::cout << '[' << u << ',' << v << ']';
  }
  std::cout << "]}\n";
  if (argc > 1) {
    std::ofstream output(argv[1],std::ios::binary);
    for (int mask = 1; mask < masks; ++mask) {
      for (int v = 0; v < n; ++v) {
        int d = distance[index(mask,v)]; assert(d >= 0 && d < 65536);
        const char bytes[] = {static_cast<char>(d & 255), static_cast<char>((d >> 8) & 255)};
        output.write(bytes,2);
      }
    }
    assert(output);
  }
}
