/* Translate a search trace to a proof over the actual edge and face terms.
   A Tseitin clause is a theorem of the Boolean algebra, never a premise.
   The remaining unit clauses are projections from the counterexample. */
#include "prover/logic/boolean-prover.h"
#include "prover/core/load-axioms.h"
#include "prover/core/record.h"
#include "prover/core/setup.h"
#include "prover/core/cache.h"
#include "prover/core/recipes.h"
#include "prover/logic/signed.h"
#include "sat/lrat.h"
#include "sat/equality.h"
#include "sat/proving-clauses.h"
#include <inttypes.h>
#include <stdlib.h>

typedef struct { int64_t v[3]; size_t n; } Clause;
static Symbol *atoms;
static size_t width;
static Symbol lit(int64_t i) {
    theory_require(i && i >= -(int64_t)width && i <= (int64_t)width, "wire");
    return i > 0 ? atoms[i-1] : unary(boolean.Not, atoms[-i-1]);
}
static Symbol clause(Clause c) {
    Symbol t = lit(c.v[0]);
    for (size_t j=1; j<c.n; ++j) t=term(boolean.Or,t,lit(c.v[j]));
    return t;
}

/* Cache one introduction and two projection laws for each sign choice. */
static BooleanLemma *lemmas[4][3];
static Theorem introduce(Clause *triple, unsigned which) {
    int64_t a=triple[0].v[1], b=triple[1].v[1];
    unsigned sign=(a<0)+2*(b<0);
    BooleanLemma **law=&lemmas[sign][which];
    if (!*law) {
        Symbol x=theory_opaque("a"), y=theory_opaque("b"), args[]={x,y};
        Symbol left=a>0?x:unary(boolean.Not,x), right=b>0?y:unary(boolean.Not,y);
        Symbol out=term(boolean.And,left,right), no=unary(boolean.Not,out);
        Symbol expr=which==2 ?
            term(boolean.Or,term(boolean.Or,out,a<0?x:unary(boolean.Not,x)),
                 b<0?y:unary(boolean.Not,y)) :
            term(boolean.Or,no,which ? right:left);
        theory_require(boolean_lemma_acquire(expr,2,args,16384,law)==BOOLEAN_PROVED,"gate schema");
    }
    Symbol args[]={lit(llabs(a)),lit(llabs(b))};
    return boolean_lemma_apply(*law,2,args);
}

int main(int argc, char **argv) {
    if (argc!=5) return EXIT_FAILURE;
    SatClauses s={0};
    FILE *in=fopen(argv[1],"rb"), *spec=fopen(argv[2],"r");
    FILE *trace=fopen(argv[3],"rb"), *out=fopen(argv[4],"wb");
    theory_require(in && spec && trace && out && load_theorem_snapshot(in,&s.metadata)
                   && !fclose(in),"snapshot");
    prover_load_axioms(&s.metadata,AXIOMS_BOOL);
    s.conjunction=boolean.And;
    size_t gates;
    theory_require(fscanf(spec,"%zu%zu%zu%" SCNu64,&width,&gates,&s.count,&s.cnf)==4 &&
                   gates<width && s.count>1 && width<1000000 && s.count<1000000,"layout");
    const size_t start=3*gates+1, total=start+s.count;
    Symbol last=get_last_const(), goal=s.metadata.roles.challenge;
    atoms=calloc(width,sizeof *atoms);
    Clause *c=calloc(total,sizeof *c);
    s.clauses=calloc(s.count,sizeof *s.clauses);
    s.definitions=calloc(last+1,sizeof *s.definitions);
    Theorem *units=calloc(s.count,sizeof *units);
    bool *needed=calloc(s.count,sizeof *needed);
    theory_require(atoms && c && s.clauses && s.definitions && units && needed,"allocation");
    for(size_t i=0;i<width;++i)
        theory_require(fscanf(spec,"%" SCNu64,atoms+i)==1 && atoms[i]<=last,"atom");
    for(Symbol i=2;i<=last;++i) s.definitions[i]=theory_node(i).definition;
    c[0]=(Clause){{1},1};
    for(size_t i=1; i<start; i+=3) {
        int64_t z,a,b;
        theory_require(fscanf(spec,"%" SCNd64 "%" SCNd64 "%" SCNd64,&z,&a,&b)==3 &&
                       z>0 && z<=(int64_t)width && a>-z && a<z && b>-z && b<z,"binary gate");
        c[i]=(Clause){{-z,a},2};
        c[i+1]=(Clause){{-z,b},2};
        c[i+2]=(Clause){{z,-a,-b},3};
    }
    for(size_t i=start; i<total; ++i) {
        theory_require(fscanf(spec,"%" SCNd64,&c[i].v[0])==1,"obligation");
        c[i].n=1;
    }
    fclose(spec);
    sat_lrat_begin(s.cnf,width,atoms);
    theory_require(record_proof_begin(out),"record");
    axioms_prove_bool_metadata();
    proof_cache_begin(4096);
    proof_recipes_begin_boolean(128);
    signed_begin(); signed_prepare();
    for(size_t i=0; i<total; ++i) sat_lrat_declare(i+1,c[i].v,c[i].n);
    sat_lrat_plan(trace,argv[3]);
    for(size_t i=0;i<s.count;++i) {
        needed[i]=sat_lrat_needed(start+i+1);
        s.clauses[i]=lit(c[start+i].v[0]);
    }
    sat_prove_needed_clauses(&s,units,needed);
    for(size_t i=0;i<total;++i) if(sat_lrat_needed(i+1)) {
        const unsigned j=i ? (i-1)%3 : 0;
        Theorem fact=i>=start ? units[i-start] :
            i ? introduce(c+i-j,j) : proof_refl(boolean.True);
        Symbol symbol=clause(c[i]);
        sat_lrat_add(i+1,c[i].v,c[i].n,symbol,fact,i<start);
    }
    uint64_t setup=record_proof_input_steps();
    Theorem empty=sat_lrat_replay(trace,argv[3]);
    Theorem result=proof_rewrite_arguments(sat_not(boolean.False),empty,empty);
    Theorem answer=theory_scratch_reserve(1), id=proof_refl(s.cnf);
    theory_require(rule_substitute2(s.definitions[goal],id,id,result,answer),"apply challenge");
    ThmBody h=*get_thm(answer);
    theory_require(h.out==boolean.True && h.f==goal && h.x==X && h.y==Y,"target");
    proof_recipes_end();
    theory_require(record_proof_end() && !fclose(out),"proof export");
    printf("setup=%" PRIu64 " total=%" PRIu64 " exported=%" PRIu64 "\n",
           setup,record_proof_input_steps(),record_proof_steps());
    fclose(trace);
    for(int i=0;i<4;i++) for(int j=0;j<3;j++)
        if(lemmas[i][j]) boolean_lemma_release(lemmas[i][j]);
    sat_lrat_end();
    proof_cache_end();
    free(atoms); free(c); free(units); free(needed); free(s.clauses); free(s.definitions);
    free_theorem_metadata(&s.metadata);
}
