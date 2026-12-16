// Extract antecedents of the context equation and reflexivity from
// Josef Urban’s 599,155,587-instruction Four Colour proof. Resolve slots
// before overwriting them. The destination challenge rechecks the slice.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <stdexcept>
#include <string>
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
// Emit a subproof with only the definitions that the selected goal needs.
// Slots are resolved back to their producers before cutting the graph.
using Key = array<U, 3>;
static void put(U k) {
  while (k >= 128) {
    putchar((k & 127) | 128);
    k >>= 7;
  }
  putchar(k);
}
static U read64(FILE *f) {
  uint64_t word;
  check(fread(&word, 8, 1, f) == 1 && word <= UINT32_MAX);
  return U(word);
}
static void emit(const char *challenge, const vector<R> &rows,
                 const vector<bool> &seen, size_t names) {
  auto f = fopen(challenge, "rb");
  char hdr[8];
  check(f && fread(hdr, 8, 1, f) == 1 && !memcmp(hdr, "MiMATH\0\4", 8));
  U last = read64(f), count = read64(f);
  check(count >= 713 && last == 677 + count - 713);
  map<Key, pair<U, U>> dictionary;
  for (U i = 0; i < count; i++) {
    U out = read64(f);
    Key k = {read64(f), read64(f), read64(f)};
    if (i >= 713)
      check(out == 678 + i - 713 && out > max({k[0], k[1], k[2]}));
    if (out > max({k[0], k[1], k[2]}))
      dictionary[k] = {out, i};
  }
  fclose(f);
  vector<U> image(names, UINT32_MAX), step(rows.size() + 712, UINT32_MAX);
  for (U i = 0; i <= 677; i++)
    image[i] = i;
  for (U i = 0; i < 713; i++)
    step[i] = i;
  auto known = [](U a) {
    check(a != UINT32_MAX);
    return a;
  };
  auto name = [&](U x) { return known(image.at(x)); };
  auto idx = [&](U x) { return known(step.at(x)); };
  fwrite("MiPROOF\1", 1, 8, stdout);
  U instructions = 0;
  for (U i = 1; i < rows.size(); i++)
    if (seen[i]) {
      R r = rows[i];
      if (r.op == 2) {
        auto it = dictionary.find({name(r.b), name(r.c), name(r.d)});
        if (it != dictionary.end()) {
          image.at(r.a) = it->second.first;
          step.at(i + 712) = it->second.second;
          continue;
        }
      }
      putchar(r.op);
      ++instructions;
      if (r.op <= 2) {
        image.at(r.a) = ++last;
        put(last);
        if (r.op == 1)
          continue;
        put(name(r.b));
        put(name(r.c));
        put(name(r.d));
      } else if (r.op <= 5) {
        put(name(r.a));
        if (r.op != 5)
          put(name(r.b));
      } else {
        put(idx(r.a));
        put(idx(r.b));
        put(idx(r.c));
        put(idx(r.d));
      }
      step.at(i + 712) = count;
      put(count++);
    }
  putchar(0);
  check(fflush(stdout) == 0 && !ferror(stdout));
  fprintf(stderr, "%u instructions\n", instructions);
}

int main(int argc, char **argv) {
  check(argc == 1 || argc == 3);
  char hdr[8];
  check(fread(hdr, 8, 1, stdin) == 1 && !memcmp(hdr, "MiPROOF\1", 8));
  U N = argc == 1 ? 13577363 : stoul(argv[1]);
  check(N > 0 && N <= 599155587);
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
  if (argc == 1) {
    printf("D %u R %u\n", decl.at(1587) - 712, decl.at(4957) - 712);
    seen[332] = seen[334] = true;
  }
  seen[N] = true;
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
  if (argc == 3) {
    emit(argv[2], rows, seen, decl.size());
    return 0;
  }
  for (U i = 1; i <= N; i++)
    if (seen[i]) {
      auto r = rows[i];
      printf("%u %u %u %u %u %u\n", i, r.op, r.a, r.b, r.c, r.d);
    }
}
