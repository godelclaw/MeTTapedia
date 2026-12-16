// Locate explicit definitions from a disk challenge in a full proof.
// A positive match is syntactic. A miss does not rule out aliases or
// extensionally equal expressions. Run the independent checkers separately.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <stdexcept>
#include <vector>
using namespace std;
using U = uint32_t;
using F = array<U, 4>;
using K = array<U, 3>;
#define check(b)                                                               \
  do {                                                                         \
    if (!(b)) {                                                                \
      fprintf(stderr, "bad line %d\n", __LINE__);                              \
      exit(1);                                                                 \
    }                                                                          \
  } while (0)
U u() {
  U v = 0;
  for (int j = 0; j <= 28; j += 7) {
    int c = getchar_unlocked();
    check(c >= 0 && (j < 28 || c < 16));
    v |= (c & 127u) << j;
    if (c < 128)
      return v;
  }
  abort();
}
struct Dump {
  vector<F> rows;
  U last, goal;
  Dump(const char *path) {
    auto f = fopen(path, "rb");
    char magic[8];
    check(f && fread(magic, 1, 8, f) == 8 && !memcmp(magic, "MiMATH\0\4", 8));
    auto read = [f]() {
      uint64_t w;
      check(fread(&w, 8, 1, f) == 1 && w < UINT32_MAX);
      return U(w);
    };
    last = read();
    rows.resize(read());
    for (auto &eq : rows)
      for (auto &a : eq)
        a = read();
    check(read() == 8 && read() == 7);
    goal = read();
    fclose(f);
  }
};
int main(int argc, char **argv) {
  check(argc >= 4);
  Dump disk(argv[1]), host(argv[2]);
  check(disk.rows.size() >= 134 && host.rows.size() >= 134 &&
        disk.last >= 106 && host.last >= 106);
  check(equal(disk.rows.begin(), disk.rows.begin() + 134, host.rows.begin()));
  map<K, U> dict;
  vector<U> pattern(disk.last + 1), symbols(host.last + 1);
  for (U i = 0; i < 107; i++)
    symbols[i] = pattern[i] = i + 1;
  auto node = [&](auto &v, F eq, bool train) {
    auto [out, f, x, y] = eq;
    if (out <= max({f, x, y}) || v.at(out))
      return;
    K key = {v[f], v[x], v[y]};
    if (!key[0] || !key[1] || !key[2])
      return;
    if (train)
      dict.emplace(key, dict.size() + 108);
    if (auto it = dict.find(key); it != dict.end())
      v[out] = it->second;
  };
  auto order = disk.rows;
  stable_sort(order.begin(), order.end(),
              [](auto &a, auto &b) { return a[0] < b[0]; });
  for (auto eq : order)
    node(pattern, eq, true);
  for (auto eq : host.rows)
    node(symbols, eq, false);
  vector<U> first(dict.size() + 108), eqn(first.size()), proof(first.size()),
      query;
  for (int i = 3; i < argc; i++) {
    auto p = pattern.at(stoul(argv[i]));
    if (!p)
      fprintf(stderr, "unmapped %s\n", argv[i]);
    query.push_back(p);
  }
  for (U i = 0; i < symbols.size(); i++)
    if (symbols[i])
      first[symbols[i]] = i;
  char magic[8];
  check(fread(magic, 1, 8, stdin) == 8 && !memcmp(magic, "MiPROOF\1", 8));
  vector<F> live = host.rows;
  U row = 0;
  while (int op = getchar_unlocked()) {
    check(1 <= op && op <= 7);
    ++row;
    F a{};
    if (op <= 2) {
      a[0] = u();
      check(a[0] == symbols.size());
      symbols.push_back(0);
      if (op == 1)
        continue;
      a[1] = u();
      a[2] = u();
      a[3] = u();
      node(symbols, a, false);
      U id = symbols[a[0]];
      if (id && !first[id])
        first[id] = a[0];
    } else if (op < 5) {
      a[1] = op - 3;
      a[2] = u();
      a[3] = u();
      a[0] = a[op - 1];
    } else if (op == 5) {
      a[0] = a[1] = u();
      a[3] = 1;
    } else {
      auto m = live.at(u()), x = live.at(u()), y = live.at(u()),
           t = live.at(u());
      check(m[2] == x[1] && m[3] == y[1] && x[2] == y[2] && x[3] == y[3]);
      if (op == 6)
        check(t[1] == m[0] && t[2] == x[2] && t[3] == x[3]);
      else
        check(t[1] == m[1] && t[2] == x[0] && t[3] == y[0]);
      if (op == 6)
        a = {t[0], m[1], x[0], y[0]};
      else
        a = {t[0], m[0], x[2], x[3]};
    }
    if (a[0] == 8) {
      U id = symbols.at(a[1]);
      if (id && !eqn[id])
        eqn[id] = row;
      if (id && !proof[id] && !a[2] && a[3] == 1)
        proof[id] = row;
    }
    U i = u();
    if (i >= live.size())
      live.resize(i + 1);
    live[i] = a;
  }
  check(getchar() == EOF);
  check(row && live.size() > 0);
  printf("rows %u\n", row);
  for (int i = 3; i < argc; i++) {
    auto p = query[i - 3];
    printf("%s first %u eqn %u proof %u\n", argv[i], first[p], eqn[p],
           proof[p]);
  }
}
