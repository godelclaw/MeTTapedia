/* Each valid consecutive pair in a circuit of six binary labels
   separates the ends of every edge. Compare opposite labels in pairs. */
#include "prover/logic/boolean-prover.h"
#include "prover/core/load-axioms.h"
#include "prover/core/record.h"
#include "prover/core/setup.h"
#include "prover/core/cache.h"
#include "prover/core/recipes.h"
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>

typedef struct { Symbol x, y; } Point;
static Symbol neg(Symbol x) { return unary(boolean.Not,x); }
static Symbol and(Symbol x, Symbol y) { return term(boolean.And,x,y); }
static Symbol or(Symbol x, Symbol y) { return term(boolean.Or,x,y); }
static Symbol implies(Symbol x, Symbol y) { return term(boolean.Impl,x,y); }
static Symbol plus(Symbol x, Symbol y) { return and(or(x,y),neg(and(x,y))); }
static Point compare(const Symbol *x) {
    Symbol a=plus(x[0],x[3]),b=plus(x[1],x[4]),c=plus(x[2],x[5]);
    return (Point){plus(a,b),plus(b,c)};
}
static Symbol nonzero(Point a) { return or(a.x,a.y); }
static Point join(Point a,Point b) { return (Point){plus(a.x,b.x),plus(a.y,b.y)}; }
static Symbol dependent(Point a,Point b) {
    return neg(and(and(nonzero(a),nonzero(b)),nonzero(join(a,b))));
}
static Symbol legal(const Symbol *x) {
    Symbol s=or(x[0],x[1]);
    for (int i=1;i<6;i++) s=and(s,or(x[i],x[(i+1)%6]));
    return s;
}
static void delta(Symbol *out,const Symbol *x,const Symbol *y) {
    for(int i=0;i<6;i++) out[i]=plus(x[i],y[i]);
}
static Symbol premise(const Symbol *x,const Symbol *y,const Symbol *z) {
    return and(and(legal(x),legal(y)),legal(z));
}
static Symbol rule(const Symbol *x,const Symbol *y) {
    Symbol z[6];
    delta(z,x,y);
    return implies(premise(x,y,z),dependent(compare(x),compare(y)));
}

static Symbol stamp(Point a,Point b) {
    return and(plus(a.x,b.x),or(and(neg(a.x),a.y),and(a.x,b.y)));
}
static Theorem lift_plus(Theorem x,Theorem y) {
    Theorem n=proof_diagonal_congruence(boolean.Not,proof_congruence(boolean.And,x,y));
    return proof_congruence(boolean.And,proof_congruence(boolean.Or,x,y),n);
}
static Theorem congruent_legal(Theorem *a) {
    Theorem s=proof_congruence(boolean.Or,a[0],a[1]);
    for(int i=1;i<6;i++) s=proof_congruence(boolean.And,s,proof_congruence(boolean.Or,a[i],a[(i+1)%6]));
    return s;
}
static Theorem compare_diff(Symbol *x,Symbol *y,int k) {
    Symbol a[8];
    for(int i=0;i<4;i++) {
        int j=k+(i&1)*3+i/2; a[i]=x[j]; a[i+4]=y[j];
    }
    /* Collect cross-edge differences in two groups of four. */
    Theorem e[3];
    for (int i=0;i<2;i++) {
        int j=2*i; Symbol v[]={a[j],a[j+1],a[j+4],a[j+5]};
        e[i]=boolean_equation(plus(plus(v[0],v[2]),plus(v[1],v[3])),
                              plus(plus(v[0],v[1]),plus(v[2],v[3])),4,v);
    }
    Symbol w[4]; for (int i=0;i<4;i++) w[i]=plus(a[2*i],a[2*i+1]);
    e[2]=boolean_equation(plus(plus(w[0],w[2]),plus(w[1],w[3])),
                          plus(plus(w[0],w[1]),plus(w[2],w[3])),4,w);
    return proof_trans(lift_plus(e[0],e[1]),e[2]);
}
static Theorem congruent_dependent(Theorem a,Theorem b,Theorem c,Theorem d) {
    Theorem x=proof_congruence(boolean.Or,a,b), y=proof_congruence(boolean.Or,c,d);
    Theorem z=proof_congruence(boolean.Or,lift_plus(a,c),lift_plus(b,d));
    return proof_diagonal_congruence(boolean.Not,
               proof_congruence(boolean.And,proof_congruence(boolean.And,x,y),z));
}

typedef struct { Symbol guard, sum; Theorem valid; } Law;
static Symbol statement(Law a) { return implies(a.guard,neg(a.sum)); }
static void check_law(Law a) {
    ThmBody h=*get_thm(a.valid);
    theory_require(h.out==boolean.True && h.f==statement(a) && h.x==X && h.y==Y,"parity invariant");
}

static int direct;

static Theorem triangle(Symbol *u,Symbol *v,Symbol *w,Symbol guard,Symbol total) {
    if(direct) {
        Symbol args[18];
        for(int i=0;i<6;i++) {
            args[3*i]=u[i]; args[3*i+1]=v[i]; args[3*i+2]=w[i];
        }
        Theorem result;
        BooleanStatus status=boolean_prove(implies(guard,neg(total)),18,args,1500000,&result);
        theory_require(status==BOOLEAN_PROVED,"direct local rule");
        return result;
    }
    Symbol x[6],y[6],z[6];
    delta(x,u,v); delta(y,v,w); delta(z,u,w);
    Symbol args[12]; Theorem cancel[6];
    for(int i=0;i<6;i++) {
        args[i*2]=x[i]; args[i*2+1]=y[i];
        cancel[i]=boolean_equation(plus(x[i],y[i]),z[i],3,(Symbol[]){u[i],v[i],w[i]});
    }
    /* Each bit cuts two sides of the triangle. Its differences on
       the first two edges form a nonzero pair, and neighbours in
       the sequence give different pairs. The six pairs suffice to
       show two sums of opposite pairs agree. */
    Theorem dep=boolean_tautology(rule(x,y),12,args);
    /* Transport the smaller implication to the input vertices.
       The third side telescopes, and compare is linear. */
    Theorem good=proof_congruence(boolean.And,proof_refl(and(legal(x),legal(y))),
                                  congruent_legal(cancel));
    Theorem same=congruent_dependent(compare_diff(u,v,0),compare_diff(u,v,1),
                                       compare_diff(v,w,0),compare_diff(v,w,1));
    Theorem t=proof_trans(dep,proof_congruence(boolean.Impl,good,same));
    Point a=compare(u),b=compare(v),c=compare(w);
    Symbol cond=dependent(join(a,b),join(b,c));
    /* At most two labels on the triangle imply even edge parity. */
    Theorem last=boolean_tautology(implies(cond,neg(total)),6,
                      (Symbol[]){a.x,a.y,b.x,b.y,c.x,c.y});
    Theorem first=proof_as_application(t,boolean.Impl,guard,cond);
    Theorem second=proof_as_application(last,boolean.Impl,cond,neg(total));
    return proof_equation(bool_implication_transitive(first,second));
}

static Law combine(Law a,Law b) {
    Law r={and(a.guard,b.guard),plus(a.sum,b.sum),0};
    Symbol h=implies(statement(b),statement(r));
    Theorem rule=boolean_tautology(implies(statement(a),h),4,
                                   (Symbol[]){a.guard,a.sum,b.guard,b.sum});
    Theorem t=bool_apply_implication(proof_as_application(rule,boolean.Impl,statement(a),h),a.valid);
    r.valid=bool_apply_implication(proof_as_application(t,boolean.Impl,statement(b),statement(r)),b.valid);
    return r;
}

typedef struct { Symbol sum, last; } Frame;

/* The stack contains odd edges in order of arrival. Each swap and
   each deletion below yields an equation in the proof stream. */
static Theorem insert(Frame *f, int *n, Symbol s) {
    int pos=*n;
    for (;pos>0 && f[pos].last!=s;pos--) {}
    if(!pos) {
        Symbol sum=plus(f[*n].sum,s);
        f[++*n]=(Frame){sum,s};
        return proof_refl(sum);
    }
    if(pos==*n) {
        Symbol sum=f[*n].sum,prev=f[--*n].sum;
        return boolean_equation(plus(sum,s),prev,2,(Symbol[]){prev,s});
    }
    Symbol x=f[*n].last,prev=f[--*n].sum,next=plus(prev,s);
    Theorem t=boolean_equation(plus(plus(prev,x),s),plus(next,x),3,(Symbol[]){prev,x,s});
    Theorem k=insert(f,n,s);
    Symbol cur=plus(f[*n].sum,x); f[++*n]=(Frame){cur,x};
    return proof_trans(t,lift_plus(k,proof_refl(x)));
}

static Law extend(Law left,Frame *f,int *n,Symbol *u,Symbol *v,Symbol *w) {
    Symbol x[6],y[6],z[6];
    delta(x,u,v); delta(y,v,w); delta(z,u,w);
    Point a=compare(u),b=compare(v),c=compare(w);
    Symbol p=stamp(a,b), q=stamp(b,c), r=stamp(a,c);
    Law right={premise(x,y,z),plus(plus(p,q),r),0};
    right.valid=triangle(u,v,w,right.guard,right.sum);
    check_law(right);
    Law out=combine(left,right);
    Theorem flat=boolean_equation(out.sum,plus(plus(plus(left.sum,p),q),r),4,
                                  (Symbol[]){left.sum,p,q,r});
    Theorem i=insert(f,n,p);
    Theorem j=insert(f,n,q);
    Theorem k=insert(f,n,r);
    Theorem first=proof_trans(lift_plus(i,proof_refl(q)),j);
    Theorem all=proof_trans(flat,proof_trans(lift_plus(first,proof_refl(r)),k));
    out.valid=proof_trans(out.valid,proof_congruence(boolean.Impl,proof_refl(out.guard),
                              proof_diagonal_congruence(boolean.Not,all)));
    out.sum=f[*n].sum;
    check_law(out);
    return out;
}

int main(int argc, char **argv) {
    direct=argc==5 && !strcmp(argv[4],"--direct");
    if (!direct && argc!=4) return EXIT_FAILURE;
    TheoremMetadata m={0};
    FILE *in=fopen(argv[1],"rb"),*spec=fopen(argv[2],"r"),*out=fopen(argv[3],"wb");
    theory_require(in && spec && out && load_theorem_snapshot(in,&m) && !fclose(in),"statement");
    prover_load_axioms(&m,AXIOMS_BOOL);
    theory_require(record_proof_begin(out),"record");
    axioms_prove_bool_metadata();
    proof_cache_begin(4096);
    proof_recipes_begin_boolean(128);
    boolean_set_default_budget(200000);
    size_t count;
    theory_require(fscanf(spec,"%zu",&count)==1 && count>0 && count<=INT32_MAX/3,"face count");
    Frame *stack=calloc(3*count+1,sizeof(Frame)); int n=0;
    theory_require(stack,"allocation");
    stack[0].sum=boolean.False;
    Law law={boolean.True,boolean.False,0};
    law.valid=boolean_tautology(statement(law),0,NULL);
    for(size_t j=0;j<count;j++){
        Symbol args[18];
        for(int i=0;i<18;i++) {
            uint64_t v;
            theory_require(fscanf(spec,"%"SCNu64,&v)==1 && v<=m.roles.challenge,"wire");
            args[i]=v;
        }
        ScratchMark mark=theory_scratch_mark();
        law=extend(law,stack,&n,args,args+6,args+12);
        law.valid=theory_scratch_return(mark,law.valid);
    }
    int extra;
    theory_require(fscanf(spec,"%d",&extra)==EOF && feof(spec),"trailing wire data");
    theory_require(statement(law)==m.roles.challenge,"result");
    axioms_copy_theorem(law.valid,theory_scratch_reserve(1));
    proof_recipes_end();
    theory_require(record_proof_end() && !fclose(out),"proof export");
    printf("faces=%zu boundary=%d exported=%" PRIu64 "\n",count,n,record_proof_steps());
    proof_cache_end();
    free(stack); fclose(spec);
    free_theorem_metadata(&m);
}
