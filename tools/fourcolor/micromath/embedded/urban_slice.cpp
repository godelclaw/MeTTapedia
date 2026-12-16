// Extract antecedents of the context equation and reflexivity from
// Josef Urban’s 599,155,587-instruction Four Colour proof. Resolve slots
// before overwriting them. The destination challenge rechecks the slice.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <stdexcept>
#include <vector>
using namespace std;
using U = uint32_t;
void check(bool valid) {
  if (!valid)
    throw runtime_error("unexpected instruction");
}
struct R {
  U op, a, b, c, d;
};
U get() {
  U n = 0;
  for (int s = 0; s < 32; s += 7) {
    int c = getchar_unlocked();
    check(c >= 0 && (s < 28 || c < 16));
    n |= U(c & 127) << s;
    if (c < 128)
      return n;
  }
  abort();
}
int main() {
  char hdr[8];
  check(fread(hdr, 8, 1, stdin) == 1 && !memcmp(hdr, "MiPROOF\1", 8));
  constexpr U N = 13577363;
  vector<R> rows(N + 1);
  vector<U> slot, decl(678);
  vector<bool> seen(N + 1);
  for (U i = 0; i < 713; i++)
    slot.push_back(i);
  for (U i = 1; i <= N; i++) {
    U op = getchar_unlocked();
    check(op >= 1 && op <= 7);
    R r{op, get(), 0, 0, 0};
    if (op == 1 || op == 2) {
      check(r.a == decl.size());
      decl.push_back(i + 712);
    }
    if (op == 2 || op >= 6) {
      r.b = get();
      r.c = get();
      r.d = get();
    }
    if (op >= 6) {
      r.a = slot.at(r.a);
      r.b = slot.at(r.b);
      r.c = slot.at(r.c);
      r.d = slot.at(r.d);
    }
    if (op == 3 || op == 4)
      r.b = get();
    if (op != 1) {
      U d = get();
      if (d >= slot.size())
        slot.resize(d + 1);
      slot[d] = i + 712;
    }
    rows[i] = r;
  }
  printf("D %u R %u\n", decl.at(1587) - 712, decl.at(4957) - 712);
  seen[N] = seen[332] = seen[334] = true;
  auto mark = [&](U x) {
    if (x > 712)
      seen[x - 712] = true;
  };
  auto use = [&](U x) { mark(decl.at(x)); };
  for (U i = N; i > 0; i--)
    if (seen[i]) {
      auto r = rows[i];
      if (r.op >= 6) {
        mark(r.a);
        mark(r.b);
        mark(r.c);
        mark(r.d);
      } else if (r.op == 2) {
        use(r.b);
        use(r.c);
        use(r.d);
      } else if (r.op >= 3) {
        use(r.a);
        if (r.op != 5)
          use(r.b);
      }
    }
  for (U i = 1; i <= N; i++)
    if (seen[i]) {
      auto r = rows[i];
      printf("%u %u %u %u %u %u\n", i, r.op, r.a, r.b, r.c, r.d);
    }
}
