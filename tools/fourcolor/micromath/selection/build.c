/* Native Micromath Boolean statements. Start from the stock Boolean dump.
   Only projections and definitions are added, with no prover linked. */
#include "theorem-dump.h"
#include <stdlib.h>
#include <string.h>

static TheoremMetadata meta;
static Symbol And, Or, Not, Impl, p0, p1, *vars;
static Theorem slot;
static void check(bool ok, const char *why) {
    if (!ok) { fprintf(stderr, "%s\n", why); exit(EXIT_FAILURE); }
}
static Symbol lookup(const char *id) {
    Symbol s;
    check(theorem_metadata_symbol_id(&meta, id, &s), id);
    return s;
}
static Symbol def(Symbol f, Symbol x, Symbol y) {
    /* Share subformulas across different vertices. */
    static Theorem first;
    if (!first) first = slot;
    for (Theorem t = first; t < slot; ++t) {
        const ThmBody *h = get_thm(t);
        if (h->f == f && h->x == x && h->y == y) return h->out;
    }
    Symbol s = new_node_def(f, x, y, slot++);
    check(s != 0, "definition");
    return s;
}
static Symbol both(Symbol x, Symbol y) { return def(And, x, y); }
static Symbol either(Symbol x, Symbol y) { return def(Or, x, y); }
static Symbol neg(Symbol x) { return def(Not, x, x); }
static Symbol implies(Symbol x, Symbol y) { return def(Impl, x, y); }
static Symbol iff(Symbol x, Symbol y) {
    Symbol a = implies(x, y), b = implies(y, x);
    return both(a, b);
}
static Symbol add(Symbol op, Symbol s, Symbol t) { return s ? def(op, s, t) : t; }

static void inputs(unsigned n) {
    vars = calloc(n, sizeof *vars);
    check(vars != NULL, "input storage");
    Symbol rest = X;
    for (unsigned i = 0; i < n; ++i) {
        vars[i] = def(p0, rest, rest);
        rest = def(p1, rest, rest);
        char name[32];
        snprintf(name, sizeof name, "input%u", i);
        check(theorem_metadata_add_symbol_id(&meta, name, vars[i]), "projection");
    }
}

/* Force a centre with clique contacts on four vertices. For five, if
   all centres split, prove the bound of two contacts at vertex zero.
   Edges are indexed lexicographically on unordered pairs. */
static Symbol contact(unsigned n) {
    Symbol e[5][5] = {{0}}, split[5] = {0}, chords = 0, all = 0, high = 0;
    inputs(n*(n-1)/2);
    unsigned k = 0;
    for (unsigned i = 0; i < n; ++i)
        for (unsigned j = i+1; j < n; ++j) e[i][j] = e[j][i] = vars[k++];
    for (unsigned x = 0; x < n; ++x) {
        for (unsigned y = 0; y < n; ++y) for (unsigned z = y+1; z < n; ++z) {
            if (x == y || x == z) continue;
            Symbol arms = both(e[x][y], e[x][z]);
            Symbol fork = both(arms, neg(e[y][z]));
            split[x] = add(Or, split[x], fork);
            for (unsigned w = x+1; w < n; ++w) {
                if (w == y || w == z) continue;
                /* One orientation for each pair of possible diagonals. */
                if (x < y) {
                    Symbol other = both(e[w][y], e[w][z]);
                    Symbol square = both(arms, other);
                    Symbol diagonal = either(e[x][w], e[y][z]);
                    chords = add(And, chords, implies(square, diagonal));
                }
                if (!x && z < w) high = add(Or, high, both(arms, e[x][w]));
            }
        }
        all = add(And, all, split[x]);
    }
    if (n == 4) return implies(chords, neg(all));
    return implies(both(chords, all), neg(high));
}

/* A centre misses y=0 and z=1 and sees all of 2,3,4. The ten bits
   describe the graph on those five other vertices. A split at each
   of y,z and the square chords force an induced pentagon through
   the centre. Only the squares used by the argument are needed. */
static Symbol gap(void) {
    Symbol e[5][5] = {{0}}, split[2] = {0}, chords = 0, path = 0;
    inputs(10);
    unsigned k = 0;
    for (unsigned i = 0; i < 5; ++i)
        for (unsigned j = i+1; j < 5; ++j) e[i][j] = e[j][i] = vars[k++];
    for (unsigned y = 0; y < 2; ++y)
        for (unsigned a = 0; a < 5; ++a) for (unsigned b = a+1; b < 5; ++b) {
            if (a == y || b == y) continue;
            Symbol arms = both(e[y][a],e[y][b]);
            split[y] = add(Or,split[y],both(arms,neg(e[a][b])));
            if (a >= 2) chords = add(And,chords,implies(arms,e[a][b]));
        }
    for (unsigned a = 2; a < 5; ++a) for (unsigned b = 2; b < 5; ++b) if (a != b) {
        Symbol edges = both(e[0][1],both(e[0][a],e[1][b]));
        Symbol cross = either(e[0][b],e[1][a]);
        chords = add(And,chords,implies(both(edges,e[a][b]),cross));
        path = add(Or,path,both(edges,neg(either(e[a][b],cross))));
    }
    return implies(both(chords,both(split[0],split[1])),path);
}

/* On an actual six-cycle a clique is empty, a singleton, or an adjacent
   pair. Empty and pair leave a unique or chosen pairing of the fives. */
static Symbol rim(void) {
    inputs(6);
    Symbol apart = 0, valid = 0;
    for (int i = 0; i < 6; ++i)
        for (int j = i+2; j < 6 && j-i < 5; ++j)
            apart = add(Or, apart, both(vars[i], vars[j]));
    for (int size = 0; size <= 2; ++size)
        for (int i = 0; i < (size ? 6 : 1); ++i) {
            Symbol pattern = 0;
            for (int j = 0; j < 6; ++j)
                pattern = add(And, pattern, (j+6-i)%6 < size ? vars[j] : neg(vars[j]));
            valid = add(Or, valid, pattern);
        }
    return iff(neg(apart), valid);
}

/* Binary colour codes 00, 01, 10. The spare code 11 is reserved
   for the independent shared vertices. Add one modulo three. */
typedef struct { Symbol h, l; } Colour;

static Colour shift(Colour x) {
    return (Colour){x.l, neg(either(x.h, x.l))};
}
static Symbol legal(Colour x) { return neg(both(x.h, x.l)); }
static Symbol same(Colour x, Colour y) {
    Symbol h = iff(x.h, y.h), l = iff(x.l, y.l);
    return both(h, l);
}
static Symbol tip(void) {
    inputs(4);
    Colour x = {vars[0], vars[1]}, y = {vars[2], vars[3]};
    Colour u = shift(x), v = shift(y);
    Symbol lx = legal(x), ly = legal(y), lu = legal(u), lv = legal(v);
    Symbol fixed = same(x,u), before = same(x,y), after = same(u,v);
    Symbol premise = both(lx,ly), palette = both(lu,lv);
    Symbol change = neg(fixed), transfer = iff(before,after);
    return implies(premise, both(palette,both(change,transfer)));
}

/* The directed incidences are supplied by the rotation. The four names
   are arbitrary two-bit words. Ask exactly when the transported field
   is proper, testing every original incidence with its shared endpoints. */
static Symbol belt(void) {
    inputs(8);
    Colour palette[4];
    unsigned field[18];
    Symbol distinct = 0, proper = 0;
    for (unsigned i = 0; i < 4; ++i) {
        palette[i] = (Colour){vars[2*i],vars[2*i+1]};
        for (unsigned j = 0; j < i; ++j)
            distinct = add(And,distinct,neg(same(palette[i],palette[j])));
    }
    for (unsigned i = 0; i < 18; ++i) {
        char kind;
        unsigned position;
        check(scanf(" %c%u", &kind, &position) == 2 && position < 6, "belt site");
        check(kind == 'c' || kind == 't' || kind == 's', "site type");
        field[i] = kind == 's' ? 3 : (position + (kind == 't')) % 3;
    }
    for (unsigned d = 0; d < 96; ++d) {
        unsigned i, j;
        check(scanf("%u%u", &i, &j) == 2 && i < 18 && j < 18, "dart");
        /* The order of the endpoints is immaterial to inequality. */
        unsigned x = field[i], y = field[j];
        proper = add(And,proper,neg(same(palette[x > y ? x : y],palette[x > y ? y : x])));
    }
    char extra;
    check(scanf(" %c", &extra) == EOF, "extra incidence");
    return iff(distinct,proper);
}

/* One row of the longitudinal cut. Inputs are old seam validity, old
   word equality, then the new phases on the two sides. Column 2 takes
   the left phase, column 3 the complement of the right phase. */
static Symbol seam(void) {
    inputs(4);
    Symbol previous = iff(vars[0], vars[1]);
    Symbol edge = neg(iff(vars[2], neg(vars[3])));
    Symbol equal = iff(vars[2], vars[3]);
    Symbol good = both(vars[0], edge), same = both(vars[1], equal);
    return implies(previous, iff(good, same));
}

/* A prefix starts with the same guard on both sides. Any guard may
   be supplied, including true. Two fresh phase projections per row. */
static Symbol strip(unsigned height) {
    inputs(1 + 2*height);
    Symbol good = vars[0], same = vars[0];
    for (unsigned r = 0; r < height; ++r) {
        Symbol x = vars[2*r+1], y = vars[2*r+2];
        good = both(good, neg(iff(x, neg(y))));
        same = both(same, iff(x, y));
    }
    return iff(good, same);
}

#include "shell.h"

static Symbol shell(unsigned n) {
    inputs(3*n);
    Symbol q[WIDTH], all = 0;
    q[0] = implies(vars[0],vars[0]);
    for (unsigned j = 1; j < WIDTH; ++j) q[j] = neg(q[0]);
    for (unsigned i = 1; i <= n; ++i) {
        Spoke s = spoke(vars[3*i-3],vars[3*i-2],vars[3*i-1]);
        all = add(And,all,s.outside);
        advance(q,s,i);
    }
    return both(neg(q[2*n+1]),iff(all,q[2*n]));
}

int main(int argc, char **argv) {
    if (argc != 4) return EXIT_FAILURE;
    FILE *f = fopen(argv[1], "rb");
    check(f && load_theorem_snapshot(f, &meta) && !fclose(f) && !meta.roles.challenge,
          "expected a Boolean foundation");
    And = lookup("bool.And"); Or = lookup("bool.Or"); Not = lookup("bool.Not");
    Impl = lookup("bool.Impl"); p0 = lookup("bool.P0"); p1 = lookup("bool.P1");
    slot = get_thm_used_space();
    Symbol goal = 0;
    if (!strcmp(argv[2], "four")) goal = contact(4);
    if (!strcmp(argv[2], "five")) goal = contact(5);
    if (!strcmp(argv[2], "rim")) goal = rim();
    if (!strcmp(argv[2], "tip")) goal = tip();
    if (!strcmp(argv[2], "gap")) goal = gap();
    if (!strcmp(argv[2], "diagram")) goal = belt();
    if (!strcmp(argv[2], "belt")) goal = belt();
    if (!strcmp(argv[2], "shell1")) goal = shell(1);
    if (!strcmp(argv[2], "shell2")) goal = shell(2);
    if (!strcmp(argv[2], "shell7")) goal = shell(7);
    if (!strcmp(argv[2], "seam")) goal = seam();
    if (!strncmp(argv[2], "strip", 5)) {
        char *end;
        unsigned long h = strtoul(argv[2]+5, &end, 10);
        check(!*end && h && h <= (UINT32_MAX-1)/2, "height");
        goal = strip((unsigned)h);
    }
    check(goal && theorem_metadata_set_role(&meta, "challenge", goal), "goal");
    f = fopen(argv[3], "wb");
    check(f && dump_theorem_snapshot_metadata(f, &meta) && !fclose(f), "snapshot");
}
