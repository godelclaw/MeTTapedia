/* For a connected set of equalities it is enough to pass one bit.
   The same rule joins any two trees at the edge between their roots. */
#include "prover/logic/boolean-prover.h"
#include "prover/core/load-axioms.h"
#include "prover/core/record.h"
#include "prover/core/setup.h"
#include "prover/core/cache.h"
#include "prover/core/recipes.h"
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>

static Symbol and(Symbol x, Symbol y) { return term(boolean.And,x,y); }
static Symbol neg(Symbol x) { return unary(boolean.Not,x); }
static Symbol imp(Symbol x, Symbol y) { return term(boolean.Impl,x,y); }
static Symbol same(Symbol x, Symbol y) { return and(imp(x,y),imp(y,x)); }

typedef struct {
    Symbol root, yes, no, edges;
    Theorem equation;
} Part;

static Symbol one(Part p) { return and(p.root,p.yes); }
static Symbol zero(Part p) { return and(neg(p.root),p.no); }
static Symbol all(Part p) { return term(boolean.Or,one(p),zero(p)); }

static Part leaf(Symbol x) {
    Part a={x,boolean.True,boolean.True,boolean.True,0};
    a.equation=boolean_tautology(all(a),1,&x);
    return a;
}

static Part merge(Part a,Part b) {
    Symbol link=same(a.root,b.root);
    Part c={a.root,and(a.yes,one(b)),and(a.no,zero(b)),
            and(a.edges,and(link,b.edges)),0};
    Theorem joined=proof_congruence(boolean.And,a.equation,
        proof_congruence(boolean.And,proof_refl(link),b.equation));
    Symbol args[]={a.root,b.root,a.yes,a.no,b.yes,b.no};
    Theorem glue=boolean_equation(and(all(a),and(link,all(b))),all(c),6,args);
    c.equation=proof_trans(joined,glue);
    return c;
}

/* Child zero denotes a leaf. Later references point strictly backwards.
   Each child is consumed once. Additional graph edges use repeated leaves
   on their original wires. */
static Part read_part(FILE *f, Symbol limit, bool flat) {
    unsigned size;
    theory_require(fscanf(f,"%u",&size)==1 && size>1 && size<=4096,"tree size");
    Part *p=calloc(size,sizeof(Part));
    bool *live=calloc(size,sizeof(bool));
    Symbol *atoms=calloc(size,sizeof(Symbol));
    theory_require(p && live && atoms,"tree allocation");
    unsigned count=0;
    for(unsigned i=0;i<size;i++) {
        unsigned a;
        uint64_t b;
        theory_require(fscanf(f,"%u%"SCNu64,&a,&b)==2,"tree node");
        if(a==0) {
            theory_require(b<=limit,"node label");
            p[i]=flat?(Part){(Symbol)b,boolean.True,boolean.True,boolean.True,0}:leaf((Symbol)b);
            unsigned k=0;
            while(k<count && atoms[k]!=b) k++;
            if(k==count) atoms[count++]=b;
        } else {
            theory_require(a<=i && b>0 && b<=i && a!=b && live[a-1] && live[b-1],"tree link");
            Part x=p[a-1],y=p[b-1];
            if(flat) {
                p[i]=(Part){x.root,and(x.yes,one(y)),and(x.no,zero(y)),
                            and(x.edges,and(same(x.root,y.root),y.edges)),0};
            } else p[i]=merge(x,y);
            live[a-1]=live[b-1]=false;
        }
        live[i]=true;
    }
    for(unsigned i=0;i+1<size;i++) theory_require(!live[i],"unused node");
    Part t=p[size-1];
    if(flat) t.equation=boolean_equation(t.edges,all(t),count,atoms);
    free(p);free(live);free(atoms);
    return t;
}

int main(int argc,char **argv) {
    bool flat=argc==5 && !strcmp(argv[4],"--flat");
    if(!flat && argc!=4) return EXIT_FAILURE;
    FILE *in=fopen(argv[1],"rb"),*spec=fopen(argv[2],"r"),*out=fopen(argv[3],"wb");
    TheoremMetadata m={0};
    theory_require(in && spec && out && load_theorem_snapshot(in,&m) && !fclose(in),"statement");
    prover_load_axioms(&m,AXIOMS_BOOL);
    theory_require(record_proof_begin(out),"record");
    axioms_prove_bool_metadata();
    proof_cache_begin(4096);
    proof_recipes_begin_boolean(128);
    boolean_set_default_budget(1000000);
    Symbol guard=boolean.True,records=0;
    Theorem acc=0;
    unsigned count;
    theory_require(fscanf(spec,"%u",&count)==1 && count>0 && count<=256,"component count");
    for(unsigned i=0;i<count;i++) {
        ScratchMark mark=theory_scratch_mark();
        Part x=read_part(spec,m.roles.challenge,flat);
        Symbol active=all(x),law=same(x.edges,active);
        Theorem refl=proof_refl(x.edges);
        Theorem rewrite=proof_congruence(boolean.And,
            proof_congruence(boolean.Impl,refl,x.equation),
            proof_congruence(boolean.Impl,x.equation,refl));
        Theorem identity=boolean_tautology(imp(guard,same(x.edges,x.edges)),1,&x.edges);
        Theorem step=proof_trans(identity,proof_congruence(boolean.Impl,proof_refl(guard),rewrite));
        Theorem proof=proof_as_application(step,boolean.Impl,guard,law);
        acc=i?bool_implications_conjoin(acc,proof):proof;
        records=i?and(records,law):law;
        acc=theory_scratch_return(mark,acc);
    }
    int extra;
    theory_require(fscanf(spec,"%d",&extra)==EOF && feof(spec) && !fclose(spec),"end");
    theory_require(imp(guard,records)==m.roles.challenge,"result");
    axioms_copy_theorem(proof_equation(acc),theory_scratch_reserve(1));
    proof_recipes_end();
    theory_require(record_proof_end() && !fclose(out),"proof export");
    printf("parts=%u exported=%" PRIu64 "\n",count,record_proof_steps());
    proof_cache_end();
    free_theorem_metadata(&m);
}
