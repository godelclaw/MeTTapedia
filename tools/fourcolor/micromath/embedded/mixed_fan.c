/* A column consumes the previous side, the continuing-prefix flag,
   and its own side. Both schedules use every edge of the same fan. */
#include "prover/logic/boolean-prover.h"
#include "prover/core/load-axioms.h"
#include "prover/core/record.h"
#include "prover/core/setup.h"
#include "prover/core/cache.h"
#include "prover/core/recipes.h"
#include <inttypes.h>
#include <stdlib.h>

typedef struct { Symbol x, y; } Colour;
static Symbol neg(Symbol x) { return unary(boolean.Not,x); }
static Symbol and(Symbol x, Symbol y) { return term(boolean.And,x,y); }
static Symbol or(Symbol x, Symbol y) { return term(boolean.Or,x,y); }
static Symbol plus(Symbol x, Symbol y) { return and(or(x,y),neg(and(x,y))); }
static Colour add(Colour a, Colour b) { return (Colour){plus(a.x,b.x),plus(a.y,b.y)}; }
static Symbol apart(Colour x, Colour y) {
    Colour c=add(x,y); return or(c.x,c.y);
}
static Symbol conjunction(unsigned n,Symbol *a) {
    Symbol t=a[0];
    for(unsigned i=1;i<n;i++) t=and(t,a[i]);
    return t;
}
static Theorem prove(Symbol goal,unsigned n,Symbol *args) {
    Symbol g=boolean.True;
    Theorem t=boolean_tautology(term(boolean.Impl,g,goal),n,args);
    return proof_as_application(t,boolean.Impl,g,goal);
}

int main(int argc, char **argv) {
    bool direct=argc==5;
    if (!direct && argc!=4) return EXIT_FAILURE;
    TheoremMetadata m={0};
    FILE *in=fopen(argv[1],"rb"),*spec=fopen(argv[2],"r"),*out=fopen(argv[3],"wb");
    theory_require(in && spec && out && load_theorem_snapshot(in,&m) && !fclose(in),"statement");
    prover_load_axioms(&m,AXIOMS_BOOL);
    theory_require(record_proof_begin(out),"record");
    axioms_prove_bool_metadata();
    proof_cache_begin(4096);
    proof_recipes_begin_boolean(128);
    boolean_set_default_budget(900000);
    unsigned n;
    theory_require(fscanf(spec,"%u",&n)==1 && n%4==0 && n>0 && n<=56,"pair count");
    Symbol lo=boolean.False,hi=boolean.True,run=hi,prev=lo;
    Colour l={lo,lo},h={lo,hi},mid={hi,hi},first={hi,lo},r=l,a=mid,left=l;
    Symbol records=conjunction(6,(Symbol[]){apart(h,l),apart(h,mid),apart(h,r),
                             apart(l,mid),apart(mid,r),apart(l,a)});
    Theorem acc=prove(records,0,NULL);
    for(unsigned g=0;g<n;g+=4) {
        Symbol args[6];
        unsigned count=0;
        if(g) { args[count++]=run; args[count++]=prev; }
        Symbol chunk=0;
        Theorem valid=0;
        for(unsigned j=0;j<4;j++) {
            Symbol x=lo,vars[3];
            unsigned k=0;
            if(g+j>0) {
                uint64_t bit;
                theory_require(fscanf(spec,"%"SCNu64,&bit)==1 && bit<=m.roles.challenge,"wire");
                x=(Symbol)bit;
                args[count++]=x;
                vars[k++]=run;
                if(g+j>1) vars[k++]=prev;
                vars[k++]=x;
            }
            run=and(run,neg(x));
            Colour side={neg(run),or(run,x)},b={run,neg(run)};
            Colour u=(g+j==0)?first:l,v={hi,neg(x)};
            Symbol step=conjunction(10,(Symbol[]){apart(u,left),apart(u,a),apart(u,side),
                        apart(u,v),apart(u,h),apart(v,side),apart(v,b),apart(v,h),
                        apart(a,side),apart(side,b)});
            chunk=j?and(chunk,step):step;
            if(!direct) {
                Theorem one=prove(step,k,vars);
                valid=j?bool_implications_conjoin(valid,one):one;
            }
            left=v;
            a=b;
            prev=x;
        }
        if(direct) valid=prove(chunk,count,args);
        acc=bool_implications_conjoin(acc,valid);
        records=and(records,chunk);
    }
    Symbol end=and(apart(left,r),apart(a,r));
    acc=bool_implications_conjoin(acc,prove(end,2,(Symbol[]){prev,run}));
    records=and(records,end);
    Symbol guard=boolean.True;
    theory_require(term(boolean.Impl,guard,records)==m.roles.challenge,"result");
    axioms_copy_theorem(proof_equation(acc),theory_scratch_reserve(1));
    proof_recipes_end();
    theory_require(record_proof_end() && !fclose(out),"proof export");
    printf("pairs=%u exported=%" PRIu64 "\n",n,record_proof_steps());
    proof_cache_end();
    fclose(spec);
    free_theorem_metadata(&m);
}
