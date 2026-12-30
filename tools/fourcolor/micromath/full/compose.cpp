/*
 * Composition of witnesses in a Micromath v1 proof.  The input is a proof
 * relative to a version 4 challenge, and the output is a proof relative to
 * precisely the same challenge. See README.md for the two substitution laws.
 *
 * The native and independent Micromath checkers remain the verifiers.
 * This producer handles the 32-bit subset used by the Four Colour proof.
 */
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <map>
#include <string>
#include <stdexcept>
#include <vector>
#include <unistd.h>

using U = uint32_t;
using Wide = uint64_t;
using std::vector;
enum : U { OPAQUE = 1, DEFINE, PROJ1, PROJ2, REFL, SUB1, SUB2 };
constexpr U maxid = std::numeric_limits<U>::max();
constexpr U code_mask = 7;
constexpr U direct = 8; // native projection or reflexivity replaces a substitution
// Four bits per kind identify precisely the source positions redirected.
constexpr U shared_def = 16, shared_eq = 256, shared_derived = 4096;

static void check(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

static U operand(FILE* in) {
    U n = 0;
    for (U k = 0; k < 32; k += 7) {
        int c = getc_unlocked(in);
        check(c >= 0 && (k < 28 || c < 16), "expected 32-bit operand");
        n |= U(c & 127) << k;
        if (c < 128) return n;
    }
    throw std::runtime_error("oversized operand");
}

static U read64(FILE* f) {
    unsigned char b[8];
    check(fread(b, 1, 8, f) == 8 && !(b[4]|b[5]|b[6]|b[7]), "expected 32-bit dump value");
    return U(b[0]) | U(b[1]) << 8 | U(b[2]) << 16 | U(b[3]) << 24;
}

struct Fact {
    U out, f, x, y;
    U id;          // immutable dependency node, zero is the absent entry
    U flags;       // provenance only
    bool rhs(const Fact& z) const { return id && f == z.f && x == z.x && y == z.y; }
    bool same(const Fact& z) const { return out == z.out && rhs(z); }
};

// Retain the first proof of each right side for naming new definitions.
// Once the result is named, all four symbols have to match. The small
// direct-mapped cache may evict proofs. In exact mode preserve them all,
// including equations with the same right side and a different result.
struct Memo {
    vector<Fact> rhs, other;
    bool exact;
    Memo(U k, bool full) : rhs(size_t(full ? 3 : 1) << k),
        other(full ? 0 : size_t(1) << (k-2)), exact(full) {}
    static Wide hash(U a, U b, U c) {
        Wide z = Wide(a)*0x9E3779B185EBCA87ULL + Wide(b)*0xD6E8FEB86659FD93ULL
               + Wide(c)*0xA0761D6478BD642FULL;
        return z ^ (z >> 27);
    }
    Fact& locate(const Fact& b, bool all) {
        Wide key = hash(b.f,b.x,b.y);
        if (all) key ^= Wide(b.out)*0x9E3779B185EBCA87ULL;
        if (!exact) {
            auto& cache = all ? other : rhs;
            return cache[key & (cache.size()-1)];
        }
        // The first witness for a right side always enters via its
        // three-symbol key. Further results use their four-symbol keys.
        size_t i = ((key & 0xFFFFFFFFu)*rhs.size()) >> 32;
        for (size_t j = 0; j < rhs.size(); ++j) {
            Fact& f = rhs[i];
            if (!f.id || (all ? f.same(b) : f.rhs(b))) return f;
            if (++i == rhs.size()) i = 0;
        }
        throw std::runtime_error("equation table full");
    }
    Fact& first(const Fact& b) { return locate(b,false); }
    Fact& alternate(const Fact& b) { return locate(b,true); }
};

struct Row {
    U tag;
    U a[4]; // symbols (including result for DEFINE), or four premise IDs
};
struct Dump {
    U base, slots, truth, goal;
    vector<Fact> initial;
    explicit Dump(FILE* f) {
        char h[8];
        check(fread(h, 1, 8, f) == 8 && !memcmp(h, "MiMATH\0\4", 8), "need v4 challenge");
        base = read64(f);
        slots = read64(f);
        check(slots && slots < maxid && base < maxid, "dump too large");
        for (U i = 0; i < slots; ++i) {
            Fact z{read64(f), read64(f), read64(f), read64(f), i+1, 0};
            check(std::max({z.out,z.f,z.x,z.y}) <= base, "forward symbol in challenge");
            initial.push_back(z);
        }
        truth = read64(f);
        read64(f); // false
        goal = read64(f);
        check(truth > 1 && goal > 1 && truth <= base && goal <= base, "missing semantic roles");
        check(fclose(f) == 0, "challenge read failure");
    }
};

// Honour TMPDIR also on systems where tmpfile() ignores it.
static FILE* temporary_graph() {
    const char* dir = std::getenv("TMPDIR");
    if (!dir || !*dir) return std::tmpfile();
    std::string name = std::string(dir) + "/mm-graph-XXXXXX";
    int fd = mkstemp(name.data());
    if (fd < 0) return nullptr;
    FILE* file = unlink(name.c_str()) == 0 ? fdopen(fd, "w+b") : nullptr;
    if (!file) close(fd);
    return file;
}

struct Graph {
    const Dump& dump;
    FILE* file;
    U size; // input facts are nodes 1 through dump.slots
    vector<U> declaration;
    Wide total = 0, shared = 0, aliases = 0, via_sub = 0, shortcuts = 0;
    explicit Graph(const Dump& d) : dump(d), file(temporary_graph()), size(d.slots), declaration(d.base+1) {
        check(file, "cannot create temporary graph");
    }
    ~Graph() { fclose(file); }
    U push(const Row& r) {
        check(size < maxid-1 && fwrite(&r, sizeof r, 1, file) == 1, "dependency graph write failed");
        return ++size;
    }

    // With an explicit cut, the host may use only the module's public
    // definitions and its conclusion. Do not mix in its private lemmas.
    Wide cut = 0;
    bool layout_only = false;
    bool intern = false;
    // In a joint proof, normalize every input with the same dictionary.
    // Key the required conclusions by their host rows, independently
    // of module order, and keep immutable references to their proofs.
    bool join = false;
    std::map<Wide,Fact> targets;
    Wide install = 0;
    std::map<std::array<U,3>, Fact> interface;
    U module_end = 0;
    Wide module_steps = 0;
    // Optional rows to follow across definition sharing and slot recycling.
    // Key by the dependency node, never by its mutable physical slot.
    std::map<Wide,U> tracked;
    std::multimap<U,std::string> original;
    void follow(const std::string& label) {
        for (auto [input,id]: tracked) {
            check(id > dump.slots && id <= size, "missing or non-derived trace row");
            original.emplace(id,label + " row " + std::to_string(input));
        }
    }
    vector<Fact> library; // optional dependency audit of the finitary module
    vector<U> module_name;
    // A folded instance has a proof d = F(p,q) in slot 3 of a SUB2,
    // deriving d = H(u,v) from H = F(A,B), p = A(u,v), q = B(u,v).
    // If a second SUB2 uses that instance to fold w = H(u,v) into t,
    // a final SUB1 with m: d = F(p,q) can be replaced by the original
    // H law applied directly to w = H(u,v). Both pairs must stay fixed.
    // Keys are immutable graph IDs. Eviction just misses an opportunity.
    struct Fold { U key; Row row; bool unchanged; };
    static constexpr U window = 1u << 18;
    vector<Fold> folds;
    Wide unfolded = 0;
    bool bypass(const Fact& m, const Fact& x, const Fact& y, const Fact& t, Row& r) {
        if ((r.tag & direct) || m.x != x.out || m.y != y.out) return false;
        const Fold& b = folds[t.id % window];
        if (b.key != t.id || !b.unchanged) return false;
        const Fold& a = folds[b.row.a[0] % window];
        if (a.key != b.row.a[0] || a.row.a[3] != m.id) return false;
        r = {SUB1, {a.row.a[0], a.row.a[1], a.row.a[2], b.row.a[3]}};
        ++unfolded;
        return true;
    }
    // The Four Colour challenge uses 3 for conjunction and 8 for truth.
    // Enable the rewrite only on finding proofs of right neutrality and
    // both constant diagonals. It adds no initial equations.
    bool lowering = false, regular = false, focus = false;
    Wide simplified = 0;
    Fact peek(Memo& memo, U o, U f, U x, U y) {
        Fact want{o,f,x,y,0,0};
        auto p = memo.first(want);
        if (!p.same(want) && p.rhs(want)) p = memo.alternate(want);
        if (p.same(want)) return p;
        return {};
    }
    Fact insert(Memo& memo, Fact z, const Row& r) {
        auto& first = memo.first(z);
        auto& dest = first.id && first.out != z.out ? memo.alternate(z) : first;
        if (dest.same(z)) return dest;
        z.id = push(r);
        z.flags = r.tag;
        dest = z;
        return z;
    }
    // Get 8 = 8(x,y) by projecting onto a known diagonal. If neither
    // diagonal exists yet, derive one for x by substituting into 8 = 8(0,0).
    Fact weaken(Memo& memo, U x, U y, Fact fst, Fact snd) {
        auto known = peek(memo,8,8,x,y);
        if (known.id) return known;
        auto pair = peek(memo,8,8,x,x);
        auto alt = peek(memo,8,8,y,y);
        if (alt.id && (!pair.id || peek(memo,y,1,x,y).id)) {
            auto a = insert(memo, {y,1,x,y,0,0},{PROJ2,{x,y,0,0}});
            return insert(memo, {8,8,x,y,0,0},{SUB2,{snd.id,a.id,a.id,alt.id}});
        }
        if (!pair.id) {
            U b = peek(memo,x,0,x,0).id ? 0 : 1;
            auto p = insert(memo, {x,0,x,b,0,0},{PROJ1,{x,b,0,0}});
            auto q = insert(memo, {b,1,x,b,0,0},{PROJ2,{x,b,0,0}});
            auto witness = insert(memo, {8,8,x,b,0,0},{SUB2,{snd.id,q.id,q.id,b ? snd.id : fst.id}});
            pair = insert(memo, {8,8,x,x,0,0},{SUB1,{fst.id,p.id,p.id,witness.id}});
        }
        if (x == y) return pair;
        auto a = insert(memo, {x,0,x,y,0,0},{PROJ1,{x,y,0,0}});
        return insert(memo, {8,8,x,y,0,0},{SUB2,{fst.id,a.id,a.id,pair.id}});
    }
    // Instead of proving 8 = d(0,1) and then 8 = F(x,y), use
    // F = 3(F,8), d = F(x,y), 8 = 8(x,y) and 8 = 3(d,8) once.
    void lower(Memo& memo, Fact m, Fact x, Fact y, Fact t, Row& r) {
        if (m.x != x.out || m.y != y.out || x.x || x.y != 1 ||
            t.out != 8 || m.out == m.f || m.f < 2 || (r.tag & direct)) return;
        auto q = peek(memo,8,3,m.out,8);
        if (!q.id) return;
        auto neutral = peek(memo,0,3,0,8);
        auto fst = peek(memo,8,8,0,0), snd = peek(memo,8,8,1,1);
        if (!neutral.id || !fst.id || !snd.id) return;
        auto law = peek(memo,m.f,3,m.f,8);
        if (!law.id) {
            auto a = insert(memo, {m.f,0,m.f,1,0,0},{PROJ1,{m.f,1,0,0}});
            auto b = insert(memo, {1,1,m.f,1,0,0},{PROJ2,{m.f,1,0,0}});
            auto u = insert(memo, {8,8,m.f,1,0,0},{SUB2,{snd.id,b.id,b.id,snd.id}});
            law = insert(memo, {m.f,3,m.f,8,0,0},{SUB1,{neutral.id,a.id,u.id,a.id}});
        }
        auto truth = weaken(memo,m.x,m.y,fst,snd);
        r = {SUB2,{law.id,m.id,truth.id,q.id}};
        ++simplified;
    }
    // A previous proof of H = F(A,A) allows a fold using A alone.
    // Alternatively derive it from H = F(A,B) and F = F(0,0).
    // For the second coordinate use the corresponding right diagonal.
    Wide commuted = 0, fresh_reverse = 0;
    Wide unaryFold = 0, unaryName = 0;
    bool unary(Memo& memo, const Fact& m, const Fact& x, const Fact& y,
               const Fact& t, Row& r, U dir) {
        const Fact& used = dir ? y : x;
        if (m.x == m.y || (r.tag & direct) || t.x == t.y) return false;
        auto known = peek(memo,t.out,t.f,used.out,used.out);
        if (!known.id || known.id >= t.id) return false;
        U u = dir ? m.y : m.x;
        auto law = peek(memo,m.out,m.f,u,u);
        if (!law.id) {
            auto tag = peek(memo,m.f,m.f,dir,dir);
            if (!tag.id) return false;
            auto p = insert(memo, {u,dir,m.x,m.y,0,0},{PROJ1+dir,{m.x,m.y,0,0}});
            law = insert(memo, {m.out,m.f,u,u,0,0},{SUB1,{tag.id,p.id,p.id,m.id}});
        }
        r = {SUB2,{law.id,used.id,used.id,known.id}};
        ++unaryFold;
        return true;
    }
    void alias(Memo& memo,const Fact& z,U dir) {
        U u = dir ? z.y : z.x;
        auto known = memo.first({0,z.f,u,u,0,0});
        if (!known.id) return;
        auto tag = peek(memo,z.f,z.f,dir,dir);
        if (!tag.id) return;
        auto p = insert(memo, {u,dir,z.x,z.y,0,0},{PROJ1+dir,{z.x,z.y,0,0}});
        insert(memo,{known.out,z.f,z.x,z.y,0,0},{SUB2,{tag.id,p.id,p.id,known.id}});
        ++unaryName;
    }
    // If F = F(1,0) has already been proved, one commuted law
    // H = F(B,A) can serve all applications of H = F(A,B).
    // Only use a reversed instance whose proof precedes the original.
    void commute(Memo& memo, const Fact& m, const Fact& x, const Fact& y,
                 const Fact& t, Row& r) {
        if (t.x == t.y || (r.tag & direct)) return;
        auto old = peek(memo,t.out,t.f,t.y,t.x);
        if (!old.id || old.id >= t.id) return;
        auto swap = peek(memo,m.f,m.f,1,0);
        if (!swap.id) return;
        auto law = peek(memo,m.out,m.f,m.y,m.x);
        if (!law.id) {
            auto a = insert(memo, {m.x,0,m.x,m.y,0,0},{PROJ1,{m.x,m.y,0,0}});
            auto b = insert(memo, {m.y,1,m.x,m.y,0,0},{PROJ2,{m.x,m.y,0,0}});
            law = insert(memo, {m.out,m.f,m.y,m.x,0,0},{SUB1,{swap.id,b.id,a.id,m.id}});
        }
        r = {SUB2,{law.id,y.id,x.id,old.id}};
        ++commuted;
    }
    // If F = F(d,d) for projection d, passing through a diagonal
    // needs just that projection. The same three premises also work
    // backwards. Use earlier equations only. The table is a hint,
    // with an exact check of the four symbols for each inference.
    static constexpr U small_mask = (1u << 22) - 1;
    vector<Fact> axis;
    vector<unsigned char> tags;
    Wide up[2]{}, down[2]{};
    static U bucket(const Fact& z, U d) {
        U u = d ? z.y : z.x;
        return Memo::hash(z.out, z.f, u + d * 0x736af55u) & small_mask;
    }
    void note(const Fact& z) {
        if (z.f >= tags.size()) tags.resize(z.f + 1);
        if (z.x == z.y && z.x < 2 && z.out == z.f) tags[z.f] |= (1 << z.x);
        if (z.x == z.y || !tags[z.f] || z.f < 2) return;
        for (U d = 0; d < 2; ++d) if (tags[z.f] & (1 << d)) {
            Fact& w = axis[bucket(z,d)];
            if (!w.id || w.f != z.f || w.out != z.out || (d ? w.y != z.y : w.x != z.x))
                w = z;
        }
    }
    void relabel(Memo& memo, const Fact& z, Row& r, bool& unchanged) {
        if (z.f < 2 || z.f >= tags.size() || !tags[z.f] || (r.tag & direct)) return;
        U latest = std::max({r.a[0],r.a[1],r.a[2],r.a[3]});
        for (U d = 0; d < 2; ++d) if (tags[z.f] & (1 << d)) {
            U u = d ? z.y : z.x;
            Fact tag = peek(memo,z.f,z.f,d,d);
            if (!tag.id || tag.id >= latest) continue;
            bool shrink = z.x == z.y;
            Fact q = shrink ? axis[bucket(z,d)] : peek(memo,z.out,z.f,u,u);
            if (!q.id || q.id >= latest || q.out != z.out || q.f != z.f
                || (d ? q.y : q.x) != u) continue;
            U a = shrink ? q.x : z.x, b = shrink ? q.y : z.y;
            Fact p = peek(memo,u,d,a,b);
            if (!p.id || p.id >= latest) continue;
            latest = std::max({tag.id,q.id,p.id});
            (shrink ? down : up)[d]++;
            r = {shrink ? SUB1 : SUB2,{tag.id,p.id,p.id,q.id}};
            unchanged = !shrink && u == d;
        }
    }

    void ingest(Memo& memo, const Dump& source, FILE* in, bool module) {
        char h[8];
        check(fread(h, 1, 8, in) == 8 && !memcmp(h, "MiPROOF\1", 8), "need v1 proof");
        vector<Fact> slot = source.initial;
        if (focus) {
            axis.resize(small_mask + 1);
            for (auto t : slot) note(t);
        }
        vector<U> name;
        if (module) {
            // A module is allowed a literal prefix of the host equations
            // and then ONLY definitions, one fresh symbol at a time.
            U prefix = 0, hi = 1;
            while (prefix < dump.slots && prefix < source.slots &&
                   dump.initial[prefix].same(source.initial[prefix])) {
                const Fact& a = slot[prefix++];
                hi = std::max({hi,a.f,a.x,a.y,a.out});
            }
            for (U i = 0; i <= hi; ++i) name.push_back(i);
            if (!join) library.resize(dump.slots+1);
            for (U i = prefix; i < source.slots; ++i) {
                Fact a = slot[i];
                check(a.out == name.size() && std::max({a.f,a.x,a.y}) < a.out,
                      "module contains an ungrounded fact");
                U target = U(declaration.size());
                Fact b{target,name[a.f],name[a.x],name[a.y],0,DEFINE};
                Fact& t = memo.first(b);
                if (t.rhs(b)) b = t;
                else {
                    b.id = push({DEFINE,{b.out,b.f,b.x,b.y}});
                    declaration.push_back(b.id);
                    if (!join) library.push_back(b);
                    t = b;
                }
                if (cut) interface[{b.f,b.x,b.y}] = b;
                slot[i] = b;
                name.push_back(b.out);
            }
            check(name.size() == size_t(source.base)+1, "incomplete module");
            module_name = name;
            fprintf(stderr, "module uses %u shared facts plus %u definitions\n",
                    prefix,source.slots-prefix);
        } else {
            for (U i = 0; i <= dump.base; ++i) name.push_back(i);
        }
        auto sym = [&]() {
            U i = operand(in);
            check(i < name.size(), "forward symbol in proof");
            return name[i];
        };
        auto fresh = [&]() {
            U i = operand(in);
            check(i == name.size() && i < maxid, "nonsequential allocation");
            check(declaration.size() < maxid, "too many symbol names");
            return U(declaration.size());
        };
        auto trace = tracked.begin();
        auto next = targets.begin();
        int opcode = getc_unlocked(in);
        Fact last{};
        while (opcode) {
            check(opcode >= int(OPAQUE) && opcode <= int(SUB2), "invalid or truncated input");
            const U op = U(opcode);
            if (++total % 50000000 == 0)
                fprintf(stderr, "%llu input, %u nodes, %llu fresh names shared\n",
                        (unsigned long long)total,size,(unsigned long long)aliases);
            if (op == OPAQUE) {
                U a = fresh();
                // No premise mentions the fresh opaque name. Specialize
                // the entire remaining derivation to the first coordinate.
                if (regular) {
                    name.push_back(0);
                    opcode = getc_unlocked(in);
                    continue;
                }
                name.push_back(a);
                declaration.push_back(push({op,{a,0,0,0}}));
                if (module && !join) library.push_back({});
                opcode = getc_unlocked(in);
                continue;
            }
            Row r{op,{}};
            Fact z{};
            bool unchanged = false;
            if (op == DEFINE) {
                U a = fresh(), f = sym(), x = sym(), y = sym();
                r = {op,{a,f,x,y}};
                z = {a,f,x,y,0,0};
            } else if (op == PROJ1 || op == PROJ2) {
                U x = sym(), y = sym();
                r = {op,{x,y,0,0}};
                z = {op == PROJ1 ? x : y,op-PROJ1,x,y,0,0};
            } else if (op == REFL) {
                U a = sym();
                r = {op,{a,0,0,0}};
                z = {a,a,0,1,0,0};
            } else {
                // Capture all four inputs before overwriting the destination.
                auto premise = [&](U k) {
                    U i = operand(in);
                    check(i < slot.size() && slot[i].id, "unwritten source slot");
                    r.a[k] = slot[i].id;
                    r.tag |= (slot[i].flags & (shared_def|shared_eq|shared_derived)) << k;
                    return slot[i];
                };
                Fact m = premise(0), x = premise(1), y = premise(2), t = premise(3);
                check(m.x == x.f && m.y == y.f && x.x == y.x && x.y == y.y, "context mismatch");
                if (op == SUB1) {
                    check(m.out == t.f && x.x == t.x && x.y == t.y, "SUB1 mismatch");
                    z = {t.out,m.f,x.out,y.out,0,0};
                } else {
                    check(m.f == t.f && x.out == t.x && y.out == t.y, "SUB2 mismatch");
                    z = {t.out,m.out,x.x,x.y,0,0};
                }
                if (z.f < 2 && z.out == (z.f ? z.y : z.x)) {
                    r = {direct | (PROJ1+z.f),{z.x,z.y,0,0}};
                } else if (z.out == z.f && !z.x && z.y == 1) {
                    r = {direct | REFL,{z.out,0,0,0}};
                }
                if (lowering && op == SUB1 && !bypass(m,x,y,t,r))
                    lower(memo,m,x,y,t,r);
                if (regular && op == SUB2 && !unary(memo,m,x,y,t,r,0) && !unary(memo,m,x,y,t,r,1))
                    commute(memo,m,x,y,t,r);
                unchanged = x.out == m.x && y.out == m.y;
                if (focus) relabel(memo,z,r,unchanged);
            }
            U dest = operand(in);
            opcode = getc_unlocked(in);
            check(dest < maxid, "oversized destination");
            if (slot.size() <= dest) slot.resize(dest+1);
            if ((cut || layout_only) && !module) {
                if (total == cut) {
                    check(op >= SUB1 && opcode && library.back().same(z),
                          "module conclusion differs from the selected host inference");
                    z = library.back();
                    z.flags = shared_eq;
                    fprintf(stderr, "replaced host row %llu by module conclusion %u\n",
                            (unsigned long long)cut,module_end);
                } else if (op == DEFINE) {
                    auto found = interface.find({z.f,z.x,z.y});
                    if (found != interface.end()) {
                        z = found->second;
                        z.flags = shared_def;
                        ++aliases;
                    } else {
                        z.id = push(r);
                        declaration.push_back(z.id);
                    }
                    name.push_back(z.out);
                } else {
                    z.id = push(r);
                    shortcuts += bool(r.tag & direct);
                }
                slot[dest] = last = z;
                continue;
            }
            if (join && !module && next != targets.end() && total == next->first) {
                check(op >= SUB1 && opcode && next->second.same(z),
                      "module conclusion differs from the selected host inference");
                z = next->second;
                z.flags = shared_eq;
                ++next;
                slot[dest] = last = z;
                if (trace != tracked.end() && trace->first == total) {
                    trace->second = z.id;
                    ++trace;
                }
                continue;
            }
            // Some specialised definitions have a direct proof. Also
            // check for a reversed equation and a proved interchange
            // before introducing a name for either orientation.
            if (regular && op == DEFINE && !memo.first(z).id) {
                if (z.f < 2)
                    insert(memo, {z.f ? z.y : z.x,z.f,z.x,z.y,0,0},
                           {PROJ1+z.f,{z.x,z.y,0,0}});
                else if (z.x == 0 && z.y == 1)
                    insert(memo, {z.f,z.f,0,1,0,0},{REFL,{z.f,0,0,0}});
            }
            if (regular && op == DEFINE && z.x != z.y && !memo.first(z).id) {
                auto old = memo.first({0,z.f,z.y,z.x,0,0});
                if (old.id) {
                    auto swap = peek(memo,z.f,z.f,1,0);
                    if (swap.id) {
                        auto a = insert(memo, {z.y,0,z.y,z.x,0,0},{PROJ1,{z.y,z.x,0,0}});
                        auto b = insert(memo, {z.x,1,z.y,z.x,0,0},{PROJ2,{z.y,z.x,0,0}});
                        insert(memo, {old.out,z.f,z.x,z.y,0,0},
                            {SUB1,{swap.id,b.id,a.id,old.id}});
                        ++fresh_reverse;
                    }
                }
            }
            if (regular && op == DEFINE && z.x != z.y && !memo.first(z).id) {
                alias(memo,z,0);
                if (!memo.first(z).id) alias(memo,z,1);
            }
            Fact& first = memo.first(z);
            bool same_rhs = first.rhs(z);
            if (op == DEFINE && same_rhs) {
                // The old proof z' = f(x,y) now also supplies the new
                // definition. In particular every use of its name agrees.
                ++aliases;
                name.push_back(first.out);
                z = first;
                z.flags = shared_def;
                if (first.flags >= SUB1) { z.flags |= shared_derived; ++via_sub; }
            } else {
                Fact* p = same_rhs && first.out != z.out ? &memo.alternate(z) : &first;
                // Keep the final rule explicit, so the last emitted fact
                // is the unchanged challenge even on an earlier cache hit.
                if (opcode && p->same(z)) {
                    ++shared;
                    z = *p;
                    z.flags = shared_eq;
                } else {
                    z.id = push(r);
                    z.flags = r.tag & code_mask;
                    if (lowering && op == SUB2 && z.flags == SUB2)
                        folds[z.id % window] = {z.id,r,unchanged};
                    if (module && !join) library.push_back(z);
                    // Keep the module visible across all scratch frames.
                    if (!p->id || p->id <= dump.slots || p->id > module_end) *p = z;
                    shortcuts += bool(r.tag & direct);
                    if (op == DEFINE) {
                        name.push_back(z.out);
                        declaration.push_back(z.id);
                    }
                }
            }
            if (focus) note(z);
            slot[dest] = last = z;
            if ((module || intern) && trace != tracked.end() && trace->first == total) {
                trace->second = z.id;
                ++trace;
            }
        }
        check(getc_unlocked(in) == EOF && !ferror(in), "trailing proof data or read failure");
        check(last.id == size && last.same({name[source.truth],name[source.goal],0,1,0,0}),
              "input does not end at true = challenge(X,Y)");
        if (intern && !module) {
            check(next == targets.end(), "missing host row");
            follow("input");
        }
        if (module) {
            check(join || library.size() == size_t(size)+1, "module audit mismatch");
            module_end = size;
            if (join) {
                check(targets.emplace(install,last).second, "repeated host cut");
                auto tag = "cut " + std::to_string(install);
                follow(tag);
                original.emplace(size,tag);
            } else follow("module");
            module_steps += total;
            total = 0;
            shared = aliases = via_sub = shortcuts = 0;
        }
        check(fflush(file) == 0, "dependency graph write failed");
    }

    // Visit sequential blocks, backwards for dependency demand, forwards
    // for emitting a tightly allocated ordinary proof.
    template<class F> void visit(bool reverse, F action) {
        constexpr U block = 1U << 18;
        vector<Row> buf(block);
        const U count = size-dump.slots;
        for (U offset = 0; offset < count; ) {
            U n = std::min(block,count-offset);
            U first = reverse ? count-offset-n : offset;
            check(!fseeko(file,off_t(first)*sizeof(Row),SEEK_SET) &&
                  fread(buf.data(),sizeof(Row),n,file) == n, "graph read failed");
            for (U k = 0; k < n; ++k) {
                U j = reverse ? n-1-k : k;
                action(dump.slots+first+j+1,buf[j]);
            }
            offset += n;
        }
    }
};

struct Pool {
    // Match ULEB128 length to the lifetime of a theorem, so short chains
    // of adjacent calls can keep using short operand names.
    std::array<vector<U>,4> available;
    U next[4] = {128,16384,2097152,2097152};
    U peak = 0;
    explicit Pool(U initial) {
        next[0] = std::min(initial,128u);
        next[1] = std::clamp(initial,128u,16384u);
        next[2] = std::clamp(initial,16384u,2097152u);
        next[3] = std::max(initial,2097152u);
    }
    void release(U k) {
        available[k < 128 ? 0 : k < 16384 ? 1 : k < 2097152 ? 2 : 3].push_back(k);
    }
    U take(U span) {
        U cls = span <= 64 ? 0 : span <= 12288 ? 1 : span <= 1500000 ? 2 : 3;
        const U limits[] = {128,16384,2097152,maxid};
        while (available[cls].empty() && next[cls] == limits[cls]) {
            check(cls < 3, "too many live slots");
            ++cls;
        }
        auto& v = available[cls];
        U k;
        if (v.empty()) k = next[cls]++;
        else { k = v.back(); v.pop_back(); }
        peak = std::max(peak,k);
        return k;
    }
};

struct Output {
    Wide bytes = 0;
    Wide op_count[8]{};
    void byte(U c) { check(putchar_unlocked(int(c)) != EOF, "proof write failed"); ++bytes; }
    void val(U n) {
        while (n >= 128) { byte((n&127)|128); n >>= 7; }
        byte(n);
    }
    void write(Graph& g) {
        // last[id] is initially the last consumer, then becomes the
        // physical slot. The two lifetimes do not overlap.
        vector<U> refs(size_t(g.size)+1), last(size_t(g.size)+1);
        refs[g.size] = 1;
        last[g.size] = g.size;
        auto mark = [&](U symbol) {
            if (symbol <= g.dump.base) return;
            U d = g.declaration[symbol];
            check(d != 0, "orphan symbol");
            if (!last[d]) last[d] = d;
        };
        g.visit(true,[&](U id,const Row& r) {
            if (!last[id]) return;
            U op = r.tag & code_mask;
            if (op >= SUB1) {
                for (U p: r.a) {
                    check(p && p < id && refs[p] != maxid, "bad premise reference");
                    if (!refs[p]++) last[p] = id;
                }
            } else if (op == DEFINE) {
                mark(r.a[1]); mark(r.a[2]); mark(r.a[3]);
            } else if (op != OPAQUE) {
                mark(r.a[0]);
                if (op != REFL) mark(r.a[1]);
            }
        });
        for (auto& entry: g.original)
            if (!last[entry.first]) fprintf(stderr, "%s pruned\n",entry.second.c_str());
        for (auto& entry: g.targets)
            check(last[entry.second.id], "replacement is outside the final dependency graph");
        bool module_goal_used = g.module_end && last[g.module_end];
        check(!g.cut || module_goal_used, "replacement is outside the final dependency graph");
        vector<Wide> module_uses(g.library.size());
        Wide module_refs = 0, module_kept = 0, module_sub = 0;
        fprintf(stderr, "final dependency slice ready\n");
        Pool slots(g.dump.slots);
        for (U i = 1; i <= g.dump.slots; ++i) {
            last[i] = i-1;
            if (!refs[i]) slots.release(i-1);
        }
        auto& symbols = g.declaration; // no longer need the declaring node
        std::fill(symbols.begin(),symbols.end(),0);
        auto sym = [&](U x) {
            if (x <= g.dump.base) return x;
            check(symbols[x], "undeclared symbol");
            return symbols[x];
        };
        U frontier = g.dump.base;
        Wide count = 0, kept_direct = 0, used_def = 0, used_eq = 0, used_derived = 0;
        for (unsigned char c: std::array<unsigned char,8>{'M','i','P','R','O','O','F',1}) byte(c);
        auto trace = g.original.begin();
        g.visit(false,[&](U id,const Row& r) {
            if (!last[id]) return;
            ++count;
            U op = r.tag & code_mask;
            ++op_count[op];
            if (id <= g.module_end) ++module_kept;
            while (trace != g.original.end() && trace->first <= id) {
                if (trace->first == id)
                    fprintf(stderr, "%s becomes row %llu\n", trace->second.c_str(),
                            (unsigned long long)count);
                ++trace;
            }
            if (!g.join && id == g.module_end)
                fprintf(stderr,"emitted module goal at row %llu\n",(unsigned long long)count);
            byte(op);
            kept_direct += bool(r.tag & direct);
            auto redirected = [&](U bit) {
                return __builtin_popcount((r.tag/bit) & 15u);
            };
            used_def += redirected(shared_def);
            used_eq += redirected(shared_eq);
            used_derived += redirected(shared_derived);
            if (op >= SUB1) {
                for (U p: r.a) {
                    if (!g.join && id > g.module_end && p > g.dump.slots && p <= g.module_end) {
                        ++module_uses[p]; ++module_refs;
                        if (g.library[p].flags >= SUB1) ++module_sub;
                    }
                    val(last[p]);
                    check(refs[p] != 0, "underflow");
                    if (!--refs[p]) slots.release(last[p]);
                }
            } else if (op <= DEFINE) {
                val(symbols[r.a[0]] = ++frontier);
                if (op == OPAQUE) return;
                val(sym(r.a[1])); val(sym(r.a[2])); val(sym(r.a[3]));
            } else {
                val(sym(r.a[0]));
                if (op != REFL) val(sym(r.a[1]));
            }
            U s = slots.take(last[id]-id);
            val(s);
            last[id] = s;
            if (!refs[id]) slots.release(s);
        });
        byte(0);
        check(!fflush(stdout), "proof flush failed");
        if (g.module_end && !g.join) {
            Wide distinct = 0;
            struct Operators { Wide total=0, derived=0, applied=0; U example=0; };
            vector<Operators> profile(g.module_name.size());
            for (U i = g.dump.slots+1; i <= g.module_end; ++i) {
                if (!module_uses[i]) continue;
                ++distinct;
                auto z = g.library[i];
                // Identify a premise by an original module operator rather
                // than by any name attached to the full proof afterwards.
                for (U f = 2; f < g.module_name.size(); ++f) {
                    if (g.module_name[f] != z.f) continue;
                    Operators& a = profile[f];
                    a.total += module_uses[i];
                    if (z.flags >= SUB1) {
                        a.derived += module_uses[i];
                        a.example = i;
                        if (z.x || z.y != 1) a.applied += module_uses[i];
                    }
                }
            }
            for (U f = 2; f < profile.size(); ++f) {
                const auto& a = profile[f];
                if (!a.total) continue;
                fprintf(stderr,"operator %u references %llu derived %llu specialized %llu example %u\n",
                        f,(unsigned long long)a.total,(unsigned long long)a.derived,
                        (unsigned long long)a.applied,a.example);
            }
            fprintf(stderr,"{\"module_input_steps\":%llu,\"module_rows_retained\":%llu,"
                    "\"module_goal_consumed\":%s,\"direct_uses\":%llu,"
                    "\"uses_of_derived_equations\":%llu,\"distinct_imports\":%llu}\n",
                    (unsigned long long)g.module_steps,(unsigned long long)module_kept,
                    module_goal_used ? "true" : "false",(unsigned long long)module_refs,
                    (unsigned long long)module_sub,(unsigned long long)distinct);
        }
        fprintf(stderr,
            "{\"input_steps\":%llu,\"definition_reuses\":%llu,\"from_substitution\":%llu,"
            "\"equation_reuses\":%llu,\"direct_rules\":%llu,\"working_nodes\":%u,"
            "\"output_steps\":%llu,\"output_bytes\":%llu,\"highest_destination\":%u,"
            "\"used_remapped_definition_operands\":%llu,\"of_these_from_substitution\":%llu,"
            "\"used_shared_equation_operands\":%llu,\"retained_direct_rules\":%llu,"
            "\"opcodes\":[%llu,%llu,%llu,%llu,%llu,%llu,%llu]}\n",
            (unsigned long long)g.total,(unsigned long long)g.aliases,(unsigned long long)g.via_sub,
            (unsigned long long)g.shared,(unsigned long long)g.shortcuts,g.size-g.dump.slots,
            (unsigned long long)count,(unsigned long long)bytes,slots.peak,
            (unsigned long long)used_def,(unsigned long long)used_derived,
            (unsigned long long)used_eq,(unsigned long long)kept_direct,
            (unsigned long long)op_count[1],(unsigned long long)op_count[2],
            (unsigned long long)op_count[3],(unsigned long long)op_count[4],
            (unsigned long long)op_count[5],(unsigned long long)op_count[6],
            (unsigned long long)op_count[7]);
    }
};

int main(int argc, char** argv) {
    try {
        bool layout = argc == 4 && std::string(argv[3]) == "--layout-only";
        bool join = argc >= 4 && std::string(argv[3]) == "--join";
        bool focus = argc >= 4 && std::string(argv[3]) == "--axis";
        bool regular = focus || (argc >= 4 && std::string(argv[3]) == "--commute");
        bool lowering = regular || (argc >= 4 && std::string(argv[3]) == "--reduce");
        bool intern = lowering || join || (argc >= 4 && std::string(argv[3]) == "--intern");
        check(argc == 2 || argc == 3 || layout || (join && argc <= 256) || (intern && argc <= 68) ||
              (!intern && argc >= 5 && argc <= 70),
              "usage: compose CHALLENGE.umd [cache-exponent [--layout-only | (--intern | --reduce | --commute | --axis) [input-row ...] | "
              "module.umd module.ump [cut-row [module-row ...]] | "
              "(--join module.umd module.ump cut-row [module-row ...])+ --host [input-row ...]]] < in.ump > out.ump");
        size_t digits = 0;
        auto k = argc == 2 ? 26ul : std::stoul(argv[2], &digits);
        check((argc == 2 || !argv[2][digits]) && 4 <= k && k <= (intern ? 28 : 27),
              "invalid cache exponent");
        FILE* f = fopen(argv[1],"rb");
        check(f, "cannot read challenge");
        Dump dump(f);
        Graph g(dump);
        g.layout_only = layout;
        g.intern = intern;
        g.lowering = lowering;
        g.regular = regular;
        g.focus = focus;
        if (lowering) g.folds.resize(Graph::window);
        g.join = join;
        {
            Memo memo(k,intern);
            for (auto z: dump.initial) memo.first(z) = z;
            auto number = [](const std::string& arg) {
                check(!arg.empty() && arg.find_first_not_of("0123456789") == std::string::npos,
                      "expected a row number");
                Wide value = std::stoull(arg);
                check(value != 0, "rows start at one");
                return value;
            };
            auto follow = [&](int& j) {
                g.tracked.clear();
                while (j < argc && std::strncmp(argv[j],"--",2) != 0) {
                    check(g.tracked.emplace(number(argv[j]),0).second,"repeated trace row");
                    ++j;
                }
            };
            auto load = [&](int j) {
                FILE* spec = fopen(argv[j],"rb");
                FILE* proof = fopen(argv[j+1],"rb");
                check(spec && proof,"cannot open module input");
                Dump module(spec);
                g.ingest(memo,module,proof,true);
                check(!fclose(proof),"cannot close module proof");
            };
            if (join) {
                int j = 3;
                while (j < argc && !std::strcmp(argv[j],"--join")) {
                    check(j+3 < argc,"missing joint module arguments");
                    int start = j+1;
                    g.install = number(argv[j+3]);
                    j += 4;
                    follow(j);
                    load(start);
                }
                check(j < argc && !std::strcmp(argv[j],"--host"),"missing --host");
                ++j;
                follow(j);
                check(j == argc,"unexpected host option");
            } else if (intern || argc >= 5) {
                if (!intern && argc >= 6) g.cut = number(argv[5]);
                int j = intern ? 4 : std::min(argc,6);
                follow(j);
                check(j == argc,"unexpected option");
                if (!intern) load(3);
            }
            g.ingest(memo,dump,stdin,false);
        }
        fprintf(stderr,"dependency graph ready\n");
        if (regular) fprintf(stderr,"unary %llu %llu\n",(unsigned long long)g.unaryFold,(unsigned long long)g.unaryName);
        if (regular) fprintf(stderr,"newrev %llu\n",(unsigned long long)g.fresh_reverse);
        if (regular) fprintf(stderr,"flips %llu\n",(unsigned long long)g.commuted);
        if (g.lowering)
            fprintf(stderr,"neutral %llu, unfolded %llu\n",
                    (unsigned long long)g.simplified,(unsigned long long)g.unfolded);
        if (focus) fprintf(stderr,"axis %llu %llu %llu %llu\n",
            (unsigned long long)g.up[0],(unsigned long long)g.up[1],
            (unsigned long long)g.down[0],(unsigned long long)g.down[1]);
        Output out;
        out.write(g);
        return 0;
    } catch (const std::exception& e) {
        fprintf(stderr,"compose: %s\n", e.what());
        return 1;
    }
}
