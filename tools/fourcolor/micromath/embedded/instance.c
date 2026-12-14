/* Evaluate the closed counterexample-and-repair diagram once per node.
   The only operations above the stock foundation are negation and meet. */
#include "prover/logic/bool.h"
#include "prover/core/load-axioms.h"
#include "prover/core/record.h"
#include "prover/core/setup.h"
#include <inttypes.h>
#include <stdlib.h>

int main(int argc, char **argv) {
    if (argc!=3) return EXIT_FAILURE;
    TheoremMetadata m={0};
    FILE *in=fopen(argv[1],"rb"), *out=fopen(argv[2],"wb");
    theory_require(in && out && load_theorem_snapshot(in,&m) && !fclose(in),"statement");
    prover_load_axioms(&m,AXIOMS_BOOL);
    Symbol last=get_last_const();
    Theorem *value=calloc(last+1,sizeof *value);
    theory_require(value && record_proof_begin(out),"storage");
    axioms_prove_bool_metadata();
    BoolEvaluation table;
    bool_evaluation_prepare(&table);
    Symbol v[]={boolean.False,boolean.True};
    Theorem neg[2], meet[2][2];
    for(int i=0;i<2;++i) {
        value[v[i]]=proof_refl(v[i]);
        neg[i]=proof_as_application(proof_symm(table.not_table[i]),boolean.Not,v[i],v[i]);
        for(int j=0;j<2;++j)
            meet[i][j]=proof_as_application(proof_symm(table.and_table[i][j]),boolean.And,v[i],v[j]);
    }
    for(Symbol s=prover_foundation_last()+1;s<=last;++s) {
        Theorem d=theory_node(s).definition;
        ThmBody h=*get_thm(d);
        if(h.f==boolean.P0 || h.f==boolean.P1) continue;
        theory_require(value[h.x] && value[h.y] &&
                       (h.f==boolean.And || (h.f==boolean.Not && h.x==h.y)),"closed gate");
        int x=get_thm(value[h.x])->out==boolean.True;
        int y=get_thm(value[h.y])->out==boolean.True;
        Theorem step=h.f==boolean.And ? meet[x][y] : neg[x];
        value[s]=theory_scratch_reserve(1);
        theory_require(rule_substitute2(d,value[h.x],value[h.y],step,value[s]),"evaluate gate");
    }
    Theorem answer=value[m.roles.challenge];
    theory_require(answer && get_thm(answer)->out==boolean.True,"control failed");
    axioms_copy_theorem(answer,theory_scratch_reserve(1));
    theory_require(record_proof_end() && !fclose(out),"proof export");
    printf("exported=%" PRIu64 "\n", record_proof_steps());
    free(value);
    free_theorem_metadata(&m);
}
