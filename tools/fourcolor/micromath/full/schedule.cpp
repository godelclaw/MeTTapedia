/*
 * Reorder independent Micromath equations before sharing their proofs.
 * Input and output use the same v4 challenge and the v1 proof format.
 * This producer handles 32-bit operands. Check its output with Micromath.
 *
 * Suppose the input names d = f(x,y) and subsequently derives e = f(x,y).
 * If every dependency of the latter proof avoids d, move its derivation
 * first, omit the declaration of d and substitute e for d from then on.
 * The initial challenge contains neither the fresh d nor its definition.
 * Reassign fresh names in emission order, retaining the original goal.
 */
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>

#include <map>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using namespace std;
using U = uint32_t;
using Wide = uint64_t;
// A fact states o = f(x,y). Before emission id indexes a node or is
// a tagged physical slot carried from the previous window.
struct Fact {
  U o, f, x, y, id;
};
// In a definition, alt is the row of its candidate proof. In a
// substitution it is the output symbol of the derived equation.
struct Node {
  U op = 0, a[4] = {}, slot = 0, alt = 0, seen = 0;
};
constexpr U old = 1u << 31;
constexpr U width[] = {0, 1, 4, 2, 2, 1, 4, 4};
void check(bool p, const char *s) {
  if (!p)
    throw runtime_error(s);
}
U readU() {
  U n = 0;
  for (int k = 0; k < 32; k += 7) {
    int c = getchar_unlocked();
    check(c >= 0 && (k < 28 || c < 16), "truncated operand");
    n |= U(c & 127) << k;
    if (c < 128)
      return n;
  }
  throw runtime_error("oversize");
}
void putU(U n) {
  while (n >= 128) {
    putchar_unlocked((n & 127) | 128);
    n >>= 7;
  }
  putchar_unlocked(n);
}
U read64(FILE *f) {
  unsigned char b[8];
  check(fread(b, 1, 8, f) == 8 && !(b[4] | b[5] | b[6] | b[7]), "challenge");
  return U(b[0]) | U(b[1]) << 8 | U(b[2]) << 16 | U(b[3]) << 24;
}
using key = array<U, 3>;
struct hash3 {
  size_t operator()(const key &k) const {
    Wide z = Wide(k[0]) * 0x9E3779B185EBCA87ULL + Wide(k[1]) * 0xD6E8FEB86659FD93ULL +
             Wide(k[2]) * 0xA0761D6478BD642FULL;
    return z ^ (z >> 27);
  }
};
struct Schedule {
  vector<U> name, decl;
  vector<Fact> slot;
  vector<Node> nodes;
  vector<unsigned char> used;
  vector<U> freeList, order;
  unordered_map<key, U, hash3> defs;
  map<Wide, Wide> trace;
  U first = 0, last = 0;
  static constexpr U cap = 8192;
  Wide input = 0, output = 0, base = 0, hits = 0, trials = 0, success = 0, big = 0, moved = 0;
  bool dry = false;
  U newSym() {
    U a = readU();
    check(a == name.size() && a < old, "bad declaration");
    name.push_back(0);
    decl.push_back(U(nodes.size() - 1));
    return a;
  }
  U sym() {
    U a = readU();
    check(a < name.size(), "symbol");
    return a;
  }
  void head(FILE *f) {
    char h[8];
    check(f && fread(h, 1, 8, f) == 8 && !memcmp(h, "MiMATH\0\4", 8), "challenge");
    last = read64(f);
    U n = read64(f);
    check(n > 0 && n < old && last < old, "too many slots");
    for (U i = 0; i <= last; i++)
      name.push_back(i);
    slot.resize(n);
    used.resize(n);
    for (U i = 0; i < n; ++i) {
      slot[i] = {read64(f), read64(f), read64(f), read64(f), old | i};
    }
    read64(f);
    read64(f);
    read64(f);
    fclose(f);
    check(fread(h, 1, 8, stdin) == 8 && !memcmp(h, "MiPROOF\1", 8), "proof");
    if (!dry)
      check(fwrite(h, 1, 8, stdout) == 8, "output");
  }
  U physical(U id) {
    if (id & old)
      return id ^ old;
    check(id && id < nodes.size() && (nodes[id].slot & old), "unsupplied premise");
    return nodes[id].slot ^ old;
  }
  U allocate() {
    if (freeList.empty()) {
      check(used.size() < old, "slot overflow");
      used.push_back(0);
      return U(used.size() - 1);
    }
    U r = freeList.back();
    freeList.pop_back();
    return r;
  }
  void parse(U op) {
    U id = U(nodes.size());
    nodes.emplace_back();
    auto &n = nodes.back();
    n.op = op;
    if (op == 1) {
      n.a[0] = newSym();
      return;
    }
    Fact z{};
    z.id = id;
    auto &a = n.a;
    if (op == 2) {
      a[0] = newSym();
      for (int k = 1; k <= 3; k++)
        a[k] = sym();
      check(a[1] < a[0] && a[2] < a[0] && a[3] < a[0], "recursive definition");
      z = {a[0], a[1], a[2], a[3], id};
      defs[{z.f, z.x, z.y}] = id;
    } else if (op < 5) {
      a[0] = sym();
      a[1] = sym();
      z = {a[op - 3], op - 3, a[0], a[1], id};
    } else if (op == 5) {
      a[0] = sym();
      z = {a[0], a[0], 0, 1, id};
    } else {
      auto get = [&](int k) {
        U i = readU();
        check(i < slot.size() && slot[i].id, "slot");
        a[k] = slot[i].id;
        return slot[i];
      };
      Fact m = get(0), x = get(1), y = get(2), t = get(3);
      check(m.x == x.f && m.y == y.f && x.x == y.x && x.y == y.y, "context");
      if (op == 6) {
        check(m.o == t.f && x.x == t.x && x.y == t.y, "sub1");
        z = {t.o, m.f, x.o, y.o, id};
      } else {
        check(m.f == t.f && x.o == t.x && y.o == t.y, "sub2");
        z = {t.o, m.o, x.x, x.y, id};
      }
      auto it = defs.find({z.f, z.x, z.y});
      if (it != defs.end()) {
        auto &d = nodes[it->second];
        U c = d.a[0];
        if (!d.alt && c != z.o) {
          hits++;
          auto depends = [&](Fact v) { return c == v.o || c == v.f || c == v.x || c == v.y; };
          if (!depends(m) && !depends(x) && !depends(y) && !depends(t)) {
            d.alt = id;
            n.alt = z.o;
          }
        }
      }
    }
    U dest = readU();
    check(dest < old, "slot overflow");
    if (dest >= slot.size())
      slot.resize(dest + 1);
    slot[dest] = z;
  }

  // Visit only predecessors that are still unscheduled. An opcode 6
  // or 7 cites four proofs. Other rows mention symbols directly, so
  // the declarations of those symbols are also dependencies. Do not
  // emit a partial traversal on failure. The limits only cost savings.
  bool visit(U id, U avoid, U depth = 0) {
    if (id == avoid)
      return false;
    if (id < avoid || id & old)
      return true;
    if (depth > 1024 || order.size() > cap) {
      big++;
      return false;
    }
    auto &n = nodes[id];
    if (n.slot || n.seen == avoid)
      return true;
    n.seen = avoid;
    if (n.op >= 6) {
      for (U a : n.a)
        if (!visit(a, avoid, depth + 1))
          return false;
    } else {
      for (U k = n.op < 3; k < width[n.op]; k++) {
        U a = n.a[k];
        if (a >= first && !visit(decl[a - first], avoid, depth + 1))
          return false;
      }
    }
    order.push_back(id);
    return true;
  }
  // Never recycle a slot within a window. An out-of-order premise may
  // stay live longer than the corresponding slot in the input.
  void emit(U i) {
    auto &n = nodes[i];
    U op = n.op;
    if (op < 3) {
      check(last + 1 < old, "symbol overflow");
      name[n.a[0]] = ++last;
    }
    if (!dry)
      putchar_unlocked(op);
    for (U k = 0; k < width[op]; k++) {
      U a = op >= 6 ? physical(n.a[k]) : name[n.a[k]];
      if (!dry)
        putU(a);
    }
    if (op >= 2) {
      U dest = allocate();
      if (!dry)
        putU(dest);
      n.slot = old | dest;
    } else
      n.slot = old;
    ++output;
    if (!trace.empty()) {
      auto it = trace.find(base + i);
      if (it != trace.end())
        it->second = output;
    }
  }
  bool process(U window) {
    base = input;
    first = U(name.size());
    decl.clear();
    defs.clear();
    nodes.clear();
    nodes.emplace_back();
    U op = 0;
    while (nodes.size() <= window) {
      int c = getchar_unlocked();
      check(c >= 0 && c <= 7, "invalid op");
      op = U(c);
      if (!op)
        break;
      ++input;
      parse(op);
    }
    if (!op) {
      check(getchar_unlocked() == EOF && !ferror(stdin), "trailer");
      check(input > 0, "empty proof");
    }
    for (U i = 1; i < nodes.size(); i++) {
      auto &n = nodes[i];
      if (n.slot)
        continue;
      // Leave the last row in place, even at an exact window boundary.
      if (n.op == 2 && n.alt && n.alt + 1 < nodes.size()) {
        order.clear();
        trials++;
        if (visit(n.alt, i)) {
          success++;
          moved += order.size();
          for (U j : order)
            emit(j);
          n.slot = nodes[n.alt].slot;
          name[n.a[0]] = name[nodes[n.alt].alt];
          continue;
        }
      }
      emit(i);
    }
    // Rebase input slots to the physical names of their proofs. Lose
    // window-local node identities only after all users have been emitted.
    fill(used.begin(), used.end(), 0);
    for (auto &z : slot)
      if (z.id) {
        z.id = old | physical(z.id);
        used[z.id ^ old] = 1;
      }
    freeList.clear();
    for (U k = used.size(); k--;)
      if (!used[k])
        freeList.push_back(k);
    fprintf(stderr,
            "%llu input, %llu out, %llu hits, %llu trials, %llu replaced, %llu moved, %llu "
            "limited\n",
            (unsigned long long)input, (unsigned long long)output, (unsigned long long)hits,
            (unsigned long long)trials, (unsigned long long)success,
            (unsigned long long)moved, (unsigned long long)big);
    return op != 0;
  }
  void run(U window, Wide limit) {
    nodes.reserve(window + 1);
    defs.reserve(window / 7);
    while (process(window) && input < limit) {
    }
    if (!dry)
      check(putchar(0) != EOF && !fflush(stdout) && !ferror(stdout), "write failed");
    for (auto &e : trace)
      fprintf(stderr, "row %llu -> %llu\n", (unsigned long long)e.first,
              (unsigned long long)e.second);
  }
};
Wide number(const char *s) {
  check(*s, "empty argument");
  Wide n = 0;
  for (; *s; ++s) {
    check(*s >= '0' && *s <= '9', "expected an unsigned integer");
    U digit = *s - '0';
    check(n <= (UINT64_MAX - digit) / 10, "integer overflow");
    n = 10 * n + digit;
  }
  return n;
}
int main(int argc, char **argv) {
  try {
    check(argc >= 4, "usage: schedule challenge window dry_limit [rows...]");
    Schedule p;
    Wide w = number(argv[2]);
    check(w && w < old, "window");
    U window = U(w);
    Wide limit = number(argv[3]);
    p.dry = limit != 0;
    for (int j = 4; j < argc; j++)
      p.trace[number(argv[j])] = 0;
    p.head(fopen(argv[1], "rb"));
    p.run(window, limit ? limit : UINT64_MAX);
  } catch (const exception &e) {
    fprintf(stderr, "schedule: %s\n", e.what());
    return 1;
  }
}
