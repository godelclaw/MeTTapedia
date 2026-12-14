/* Prove a reusable Boolean law and instantiate it on the input projections. */
#include "prover/logic/boolean-prover.h"
#include "prover/core/load-axioms.h"
#include "prover/core/record.h"
#include "prover/core/setup.h"
#include "prover/core/cache.h"
#include "prover/core/recipes.h"
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>

static Symbol both(Symbol a, Symbol b) { return term(boolean.And, a, b); }
static Symbol neg(Symbol a) { return unary(boolean.Not, a); }
static Symbol iff(Symbol a, Symbol b) {
    Symbol f = term(boolean.Impl,a,b), g = term(boolean.Impl,b,a);
    return both(f,g);
}

/* No search over the prefix. Each new pair uses one instantiation and
   modus ponens. The previous prefix can represent any boundary test. */
static Theorem extend(Symbol *atoms, size_t n, BooleanLemma **law, uint64_t *built) {
    Symbol a = theory_opaque("left"), b = theory_opaque("right");
    Symbol x = theory_opaque("phaseL"), y = theory_opaque("phaseR");
    Symbol args[] = {a,b,x,y};
    Symbol pre = iff(a,b);
    Symbol u = both(a,neg(iff(x,neg(y)))), v = both(b,iff(x,y));
    Symbol step = term(boolean.Impl,pre,iff(u,v));
    theory_require(boolean_lemma_acquire(step,4,args,16384,law) == BOOLEAN_PROVED,
                   "prefix implication");
    a = b = atoms[0];
    Theorem current = boolean_tautology(iff(a,b),1,atoms);
    *built = record_proof_input_steps();
    for (size_t i = 1; i < n; i += 2) {
        x = atoms[i]; y = atoms[i+1];
        Symbol row[] = {a,b,x,y};
        Theorem valid = boolean_lemma_apply(*law,4,row);
        Symbol before = iff(a,b);
        a = both(a,neg(iff(x,neg(y))));
        b = both(b,iff(x,y));
        valid = proof_as_application(valid,boolean.Impl,before,iff(a,b));
        current = bool_apply_implication(valid,current);
    }
    return current;
}

/* Two conjunction trees describe the same obligation when each
   leaf of each tree occurs in the other. The leaves can be arbitrary
   predicates. In particular no case split on colour bits is needed. */
static ThmBody body(Symbol s) {
    return *get_thm(theory_node(s).definition);
}

static void project(Symbol s, Theorem from_root, Theorem *known) {
    if (known[s]) return;
    known[s] = from_root;
    ThmBody h = body(s);
    if (h.f != boolean.And) return;
    if (!known[h.x]) project(h.x, bool_implication_transitive(
        from_root, bool_and_projection(h.x,h.y,false)), known);
    if (!known[h.y]) project(h.y, bool_implication_transitive(
        from_root, bool_and_projection(h.x,h.y,true)), known);
}

static Theorem assemble(Symbol s, Theorem *known) {
    if (known[s]) return known[s];
    ThmBody h = body(s);
    theory_require(h.f == boolean.And, "missing common leaf");
    Theorem left = assemble(h.x,known);
    Theorem right = assemble(h.y,known);
    return known[s] = bool_implications_conjoin(left,right);
}

static Theorem inclusion(Symbol a, Symbol b) {
    Theorem *known = calloc(get_last_const()+1, sizeof *known);
    theory_require(known != NULL, "projection storage");
    project(a,proof_as_application(proof_symm(bool_implies_refl(a)),boolean.Impl,a,a),known);
    Theorem result = assemble(b,known);
    free(known);
    return result;
}

static Theorem regroup(Symbol challenge) {
    ThmBody ab = body(body(challenge).x);
    Theorem f = proof_equation(inclusion(ab.x,ab.y));
    Theorem g = proof_equation(inclusion(ab.y,ab.x));
    Theorem pair = proof_congruence(boolean.And, f, g);
    return proof_trans(proof_symm(bool_and_idempotent(boolean.True)),pair);
}

static Symbol either(Symbol a, Symbol b) { return term(boolean.Or,a,b); }
static Symbol implies(Symbol a, Symbol b) { return term(boolean.Impl,a,b); }
#include "shell.h"

static Theorem conjoin(Theorem a, Theorem b) {
    Theorem pair = proof_congruence(boolean.And,proof_equation(a),proof_equation(b));
    return proof_trans(proof_symm(bool_and_idempotent(boolean.True)),pair);
}

/* Retain a proof of each impossible threshold and one equivalence
   for the tight threshold. Lower counts are opaque parameters. */
static Symbol premise(Symbol *v, bool tight) {
    Symbol last = tight ? iff(v[7],v[2]) : neg(v[2]);
    return both(both(neg(v[0]),neg(v[1])),last);
}
static Symbol conclusion(Symbol *v, bool tight) {
    Spoke s = spoke(v[4],v[5],v[6]);
    Symbol q = more(s,v[0],v[1],v[2],v[3]);
    return tight ? iff(both(v[7],s.outside),q) : neg(q);
}
static BooleanLemma *acquire_count(bool tight) {
    Symbol v[8];
    for (unsigned j = 0; j < 8; ++j) v[j] = theory_opaque("slot");
    Symbol step = implies(premise(v,tight),conclusion(v,tight));
    BooleanLemma *law;
    theory_require(boolean_lemma_acquire(step,tight ? 8 : 7,v,1000000,&law) == BOOLEAN_PROVED,
                   "threshold implication");
    return law;
}
static Theorem count_shell(Symbol *atoms, unsigned n, uint64_t *built) {
    theory_require(n > 0 && n <= MAX_SPOKES,"shell size");
    Symbol q[WIDTH], all;
    Theorem bounds[WIDTH];
    q[0] = implies(atoms[0],atoms[0]);
    Theorem zero = boolean_tautology(neg(neg(q[0])),1,atoms);
    for (unsigned j = 1; j < WIDTH; ++j) {
        q[j] = neg(q[0]);
        bounds[j] = zero;
    }
    Spoke s = spoke(atoms[0],atoms[1],atoms[2]);
    advance(q,s,1);
    all = s.outside;
    bounds[3] = boolean_tautology(neg(q[3]),3,atoms);
    bounds[2] = boolean_tautology(iff(all,q[2]),3,atoms);
    BooleanLemma *high = acquire_count(false), *hit = acquire_count(true);
    *built = record_proof_input_steps();
    for (unsigned i = 2; i <= n; ++i) {
        Symbol *row = atoms+3*(i-1);
        for (unsigned j = 3*i; j >= 2*i; --j) {
            Symbol v[] = {q[j],q[j-1],q[j-2],q[j-3],row[0],row[1],row[2],all};
            bool tight = j == 2*i;
            Theorem use = boolean_lemma_apply(tight ? hit : high,tight ? 8 : 7,v);
            use = proof_as_application(use,boolean.Impl,premise(v,tight),conclusion(v,tight));
            Theorem ready = conjoin(conjoin(bounds[j],bounds[j-1]),bounds[j-2]);
            bounds[j] = bool_apply_implication(use,ready);
        }
        s = spoke(row[0],row[1],row[2]);
        advance(q,s,i);
        all = both(all,s.outside);
    }
    boolean_lemma_release(high);
    boolean_lemma_release(hit);
    return conjoin(bounds[2*n+1],bounds[2*n]);
}

int main(int argc, char **argv) {
    bool shell = argc == 4 && !strcmp(argv[3],"--shell");
    if (argc != 3 && !shell && (argc != 4 || strcmp(argv[3],"--regroup"))) return EXIT_FAILURE;
    TheoremMetadata m = {0};
    FILE *in = fopen(argv[1], "rb");
    theory_require(in && load_theorem_snapshot(in, &m) && !fclose(in), "challenge");
    prover_load_axioms(&m, AXIOMS_BOOL);
    Symbol *atoms = calloc(get_last_const()+1, sizeof *atoms);
    theory_require(atoms != NULL,"input storage");
    size_t n = 0;
    while (n <= get_last_const()) {
        char name[32];
        snprintf(name, sizeof name, "input%zu", n);
        if (!theorem_metadata_symbol_id(&m, name, &atoms[n])) break;
        ++n;
    }
    FILE *out = fopen(argv[2], "wb");
    theory_require(out && record_proof_begin(out), "proof recording");
    axioms_prove_bool_metadata();
    proof_cache_begin(512);
    proof_recipes_begin_boolean(128);
    uint64_t setup = record_proof_input_steps();
    BooleanLemma *law = NULL;
    uint64_t built;
    Theorem result;
    if (shell) {
        theory_require(n%3 == 0 && n <= 3*MAX_SPOKES,"shell arity");
        result = count_shell(atoms,n/3,&built);
    } else if (argc == 4) {
        result = regroup(m.roles.challenge);
        built = record_proof_input_steps();
    } else if (n >= 3 && n%2) {
        result = extend(atoms,n,&law,&built);
    } else {
        theory_require(boolean_lemma_acquire(m.roles.challenge, n, atoms, 1000000, &law)
                       == BOOLEAN_PROVED, "symbolic proof");
        built = record_proof_input_steps();
        result = boolean_lemma_apply(law, n, atoms);
    }
    ThmBody h = *get_thm(result);
    theory_require(h.out == boolean.True && h.f == m.roles.challenge &&
                   h.x == X && h.y == Y, "statement mismatch");
    axioms_copy_theorem(result, theory_scratch_reserve(1));
    theory_require(record_proof_end() && !fclose(out), "finish proof");
    printf("setup=%" PRIu64 " derive=%" PRIu64 " apply=%" PRIu64 " exported=%" PRIu64 "\n",
           setup, built-setup, record_proof_input_steps()-built, record_proof_steps());
    boolean_lemma_release(law);
    proof_recipes_end();
    proof_cache_end();
}
