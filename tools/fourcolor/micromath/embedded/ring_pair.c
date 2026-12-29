/* A cap uses a row of pairs and a final triple. Join the implications
   on their actual output pins. Both schedules export the same statement. */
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
static Symbol pick(Symbol s, Symbol x, Symbol y) { return or(and(s,x),and(neg(s),y)); }
static Colour choose(Symbol s, Colour a, Colour b) {
    return (Colour){pick(s,a.x,b.x),pick(s,a.y,b.y)};
}
static Colour hub, end;
static Symbol pin(Colour d) {
    return and(and(apart(hub,end),apart(d,hub)),apart(d,end));
}
typedef struct { Colour right; Symbol row, claim; } Step;
static Step next(Colour d, Colour x) {
    Symbol reset=and(apart(x,hub),apart(x,end));
    Colour r=add(hub,end);
    Colour u=choose(reset,end,add(r,d)), v=choose(reset,add(r,x),d);
    Symbol row=and(and(and(apart(u,hub),apart(u,x)),apart(v,x)),and(apart(u,v),apart(u,d)));
    return (Step){v,row,and(row,pin(v))};
}
static Theorem prove(Symbol premise,Symbol goal,unsigned n,Symbol *args) {
    Theorem t=boolean_tautology(term(boolean.Impl,premise,goal),n,args);
    return proof_as_application(t,boolean.Impl,premise,goal);
}
static Theorem take(Theorem t,Symbol a,Symbol b,bool second) {
    return bool_implication_transitive(t,bool_and_projection(a,b,second));
}
static Colour read_colour(FILE *f, Symbol limit) {
    uint64_t x,y;
    theory_require(fscanf(f,"%"SCNu64" %"SCNu64,&x,&y)==2 && x<=limit && y<=limit,"input");
    return (Colour){x,y};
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
    size_t pairs;
    theory_require(fscanf(spec,"%zu",&pairs)==1 && pairs>0 && pairs%2==0,"even pair count");
    hub=read_colour(spec,m.roles.challenge);
    end=read_colour(spec,m.roles.challenge);
    Colour d=read_colour(spec,m.roles.challenge), f=add(add(hub,end),d);
    Symbol guard=pin(d), records=and(and(apart(f,hub),apart(f,end)),apart(f,d));
    Theorem acc=prove(guard,records,6,(Symbol[]){hub.x,hub.y,end.x,end.y,d.x,d.y});
    Theorem prev=proof_as_application(proof_symm(bool_implies_refl(guard)),boolean.Impl,guard,guard);
    for(size_t i=0;i<pairs;i+=2) {
        Colour x=read_colour(spec,m.roles.challenge), y=read_colour(spec,m.roles.challenge);
        Step a=next(d,x), b=next(a.right,y);
        Symbol result=and(a.claim,b.claim);
        Theorem first,last,both;
        if(direct) {
            Theorem t=prove(pin(d),result,10,
                (Symbol[]){hub.x,hub.y,end.x,end.y,d.x,d.y,x.x,x.y,y.x,y.y});
            both=bool_implication_transitive(prev,t);
            last=take(both,a.claim,b.claim,true);
        } else {
            Theorem t=prove(pin(d),a.claim,8,
                (Symbol[]){hub.x,hub.y,end.x,end.y,d.x,d.y,x.x,x.y});
            first=bool_implication_transitive(prev,t);
            Theorem middle=take(first,a.row,pin(a.right),true);
            Theorem s=prove(pin(a.right),b.claim,8,
                (Symbol[]){hub.x,hub.y,end.x,end.y,a.right.x,a.right.y,y.x,y.y});
            last=bool_implication_transitive(middle,s);
            both=bool_implications_conjoin(first,last);
        }
        prev=take(last,b.row,pin(b.right),true);
        acc=bool_implications_conjoin(acc,both);
        records=and(records,result);
        d=b.right;
    }
    theory_require(term(boolean.Impl,guard,records)==m.roles.challenge,"result");
    axioms_copy_theorem(proof_equation(acc),theory_scratch_reserve(1));
    proof_recipes_end();
    theory_require(record_proof_end() && !fclose(out),"proof export");
    printf("pairs=%zu exported=%" PRIu64 "\n",pairs,record_proof_steps());
    proof_cache_end();
    fclose(spec);
    free_theorem_metadata(&m);
}
