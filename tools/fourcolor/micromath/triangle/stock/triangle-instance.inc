/* A chart is a finite naming function in the object language.
 * Every positive and negative test below produces an ordinary proof. */
typedef struct {
  DefinitionState *s;
  StockPair p;
  Symbol H,K,D,S,E,F,mark,h,inv,x,y,z,w,at;
  Symbol name[2][15];
  Theorem markEq,typed[2][15],values[2][15];
} StockChart;
static void stock_guard_prepare(DefinitionState*s){
  stock_prepare(s);
  (void)list_truth(s,"list-cons-equality",X,Y);
  (void)list_truth(s,"list-length-natural",X,Y);
  (void)fun_graph_value(s,X,Y,X);
  (void)four_color_digit_equal(s,0,1);(void)four_color_digit_equal(s,1,0);
  (void)four_color_finitary_fact(s,"triangle-stock-rings",X,Y);
  (void)four_color_finitary_fact(s,"triangle-stock-graphs",X,Y);
  (void)four_color_finitary_fact(s,"diagram-triangle-guard",X,Y);
}
static Theorem sn_refl(Symbol x){return truth(boolean.True,eq_reflexive(x));}
static Theorem sn_neq(DefinitionState*s,Symbol a,Symbol b){
  theory_require(a!=b,"distinct disk labels");
  if((a==boolean.False||a==boolean.True)&&(b==boolean.False||b==boolean.True))
    return digit_distinct(s,a==boolean.True,b==boolean.True,boolean.True);
  Symbol test=eq_value(a,b),g=both(boolean.True,test);
  Theorem same=sc_right(logic_assume(g)),split;
  ThmBody l=*get_thm(theory_node(a).definition),r=*get_thm(theory_node(b).definition);
  theory_require(l.f==r.f,"comparable disk labels");
  if(l.f==boolean.Pair)split=apply(truth(g,eq_pair_injective(l.x,l.y,r.x,r.y)),same);
  else{
    theory_require(l.f==require_list_cons(s),"binary label paths");
    split=rewrite(same,list(s,"list-cons-equality",pair(l.x,l.y),pair(r.x,r.y),g));
  }
  bool first=l.x!=r.x;
  Theorem hit=first?sc_left(split):sc_right(split);
  if(!first&&l.f!=boolean.Pair){
    hit=chain(logic_eq_symmetry(exact(g,stock_identity(s,l.y))),hit);
    hit=chain(hit,exact(g,stock_identity(s,r.y)));
  }
  Theorem miss=sn_neq(s,first?l.x:l.y,first?r.x:r.y);
  return reject(test,contradict(hit,logic_weaken(g,miss),boolean.False));
}
/* A literal set is zero, a singleton, or a binary union. */
static Theorem sn_find(Symbol x,Symbol setTerm){
  if(setTerm==boolean.False)return 0;
  ThmBody node=*get_thm(theory_node(setTerm).definition);
  if(node.f==sets.Singleton){
    if(node.x!=x)return 0;
    return fol_rewrite_reverse(sn_refl(x),set_singleton_membership(x,x));
  }
  theory_require(node.f==sets.Union2,"finite chart domain");
  Theorem hit=sn_find(x,node.y);
  if(hit)hit=logic_or_intro(hit,set_in(x,node.x),true);
  else{
    hit=sn_find(x,node.x);
    if(!hit)return 0;
    hit=logic_or_intro(hit,set_in(x,node.y),false);
  }
  return fol_rewrite_reverse(hit,set_union2_membership(x,node.x,node.y));
}
static Theorem sn_member(Symbol x,Symbol domain){
  Theorem t=sn_find(x,domain);
  theory_require(t!=0,"chart membership");
  return t;
}
static Symbol sn_body(StockChart*c,int d,int start,Symbol u,bool binder){
  Symbol v=boolean.False;
  for(int j=14;j>=start;j--){
    Symbol a=c->name[d][j],b=c->name[1-d][j];
    v=ite(eq_value(u,binder?ctx_lift(a):a),binder?ctx_lift(b):b,v);
  }
  return v;
}
static Theorem sn_read(StockChart*c,int d,int i){
  Symbol a=c->name[d][i],fn=d?c->inv:c->h;
  Theorem value=function_list_entry(c->s,fn,a,c->typed[d][i]);
  for(int j=0;j<=i;j++){
    Symbol test=eq_value(a,c->name[d][j]);
    Theorem guard=j==i?sn_refl(a):sn_neq(c->s,a,c->name[d][j]);
    Theorem choose=four_color_walkup_choose(test,c->name[1-d][j],sn_body(c,d,j+1,a,false),i==j,guard);
    value=chain(value,choose);
  }
  return value;
}
static void sn_init(DefinitionState*s,StockChart*c){
  StockPair p=stock_pair(s);
  *c=(StockChart){.p=p,.s=s,.at=require_graph_apply(s),.x=p.h5,.y=p.h7,.w=p.h4,.z=p.k10,
    .D=p.hNodes,.S=p.kNodes,.mark=p.Marked,
    .E=set_union2(p.hInner,set_union2(p.hCross,p.hRim)),.F=set_union2(p.kInner,set_union2(p.kCross,p.kRim)),
    .name={{p.h0,p.h1,p.h2,p.h3,p.h4,p.h5,p.h6,p.h7,p.h8,p.h9,p.h10,p.h11,p.h12,p.h13,p.h14},
           {p.k0,p.k1,p.k2,p.k4,p.k3,p.k5,p.k6,p.k9,p.k7,p.k8,p.k11,p.k12,p.k13,p.k14,p.k15}}};
  c->H=pair(c->D,c->E);c->K=pair(c->S,c->F);
  Symbol graph=require_function_graph(s);
  c->h=term(graph,c->D,sn_body(c,0,0,context.Bvar0,true));
  c->inv=term(graph,c->S,sn_body(c,1,0,context.Bvar0,true));
  for(int d=0;d<2;d++)for(int j=0;j<15;j++){
    c->typed[d][j]=sn_member(c->name[d][j],d?c->S:c->D);
    c->values[d][j]=sn_read(c,d,j);
  }
}
static int sn_index(const StockChart*c,int d,Symbol a){
  for(int j=0;j<15;j++)if(c->name[d][j]==a)return j;
  theory_require(false,"label outside the naming map");return -1;
}
static Theorem sn_edge(Symbol a,Symbol b,Symbol domain){
  Theorem direct=sn_find(set_upair(a,b),domain);
  return direct?direct:move_point(domain,sn_member(set_upair(b,a),domain),exact(boolean.True,set_upair_commutative(b,a)));
}
static Theorem sn_in_pair(Symbol a,Symbol b,bool right){
  Symbol x=right?b:a;
  Theorem row=logic_or_intro(sn_refl(x),eq_value(x,right?a:b),right);
  return fol_rewrite_reverse(row,set_upair_membership(x,a,b));
}
/* With {u,v}={a,b} and u=a, the member b can only be v. */
static Theorem sn_other(DefinitionState*s,Symbol u,Symbol v,Symbol a,Symbol b,Theorem same,Theorem first){
  Symbol g=get_thm(first)->x;
  Theorem member=move_set(b,logic_weaken(g,sn_in_pair(a,b,true)),logic_eq_symmetry(same));
  Theorem casesB=fol_rewrite(member,set_upair_membership(b,u,v));
  Symbol l=both(g,eq_value(b,u)),r=both(g,eq_value(b,v));
  Theorem absurd=chain(sc_right(logic_assume(l)),logic_weaken(l,first));
  Theorem no=contradict(absurd,logic_weaken(l,sn_neq(s,b,a)),eq_value(v,b));
  return logic_or_cases(casesB,no,logic_eq_symmetry(sc_right(logic_assume(r))));
}
static Theorem sn_orient(DefinitionState*s,Theorem same){
  Symbol g=get_thm(same)->x;
  ThmBody eq=view(get_thm(same)->y,equality_axioms.Eq),i=view(eq.x,sets.Upair),j=view(eq.y,sets.Upair);
  Symbol u=i.x,v=i.y,a=j.x,b=j.y;
  Theorem member=move_set(u,logic_weaken(g,sn_in_pair(u,v,false)),same);
  Theorem sides=fol_rewrite(member,set_upair_membership(u,a,b));
  Symbol l=both(g,eq_value(u,a)),r=both(g,eq_value(u,b));
  Theorem left=sc_right(logic_assume(l)),right=sc_right(logic_assume(r));
  Theorem reversed=chain(logic_weaken(r,same),exact(r,set_upair_commutative(a,b)));
  Theorem ab=tc_binary(boolean.Pair,left,sn_other(s,u,v,a,b,logic_weaken(l,same),left));
  Theorem ba=tc_binary(boolean.Pair,right,sn_other(s,u,v,b,a,reversed,right));
  return logic_or_cases(sides,logic_or_intro(ab,get_thm(ba)->y,false),logic_or_intro(ba,get_thm(ab)->y,true));
}
typedef enum {SN_FORWARD,SN_INVERSE,SN_TAIL,SN_OLD,SN_NEW} SnCase;
static Theorem sn_incidence(StockChart*c,Symbol u,Symbol v,bool old);
static Theorem sn_concrete(StockChart*c,SnCase mode,Symbol t){
  DefinitionState*s=c->s;Symbol at=c->at,g=boolean.True;
  if(mode==SN_FORWARD||mode==SN_INVERSE){
    int i=sn_index(c,0,t);
    Theorem eval=c->values[0][i];
    if(mode==SN_FORWARD)return move_point(c->S,c->typed[1][i],logic_eq_symmetry(eval));
    Theorem neqz=fol_object_congruence(eval,neg(eq_value(context.Bvar0,ctx_lift(c->z))));
    Theorem ok=rewrite(sn_neq(s,c->name[1][i],c->z),logic_eq_symmetry(neqz));
    Theorem back=chain(sc_under(eval,at,c->inv,true),c->values[1][i]);
    return sc_join(ok,back);
  }
  if(mode==SN_TAIL){
    Symbol r=c->p.hRest,v=c->p.kRest;
    Theorem l=proof_trans(proof_congruence(at,stock_identity(s,r),proof_refl(t)),stock_at(s,r,t));
    Theorem q=proof_trans(proof_congruence(at,stock_identity(s,v),proof_refl(t)),stock_at(s,v,t));
    int i=sn_index(c,0,get_thm(l)->f);
    Theorem mem=move_point(c->D,c->typed[0][i],exact(g,proof_symm(l)));
    Theorem check=chain(sc_under(exact(g,l),at,c->h,true),c->values[0][i]);
    return sc_join(mem,chain(check,exact(g,proof_symm(q))));
  }
  ThmBody endpoints=view(t,boolean.Pair);
  return sn_incidence(c,endpoints.x,endpoints.y,mode==SN_OLD);
}
/* Eliminate membership structurally. Each leaf checks a named vertex,
 * an ordinal index, or one of the two orientations of a named edge. */
typedef struct {StockChart*c;SnCase mode;Symbol predicate,target;} SnElimination;
static Theorem sn_leaf(SnElimination*d,Theorem eq){
  Symbol actual=view(get_thm(eq)->y,equality_axioms.Eq).y;
  Theorem point=sn_concrete(d->c,d->mode,actual);
  Theorem same=fol_predicate_congruence(logic_eq_symmetry(eq),d->predicate);
  return fol_align_conclusion(rewrite(logic_weaken(get_thm(eq)->x,point),same),d->target);
}
static Theorem sn_eliminate(SnElimination*d,Theorem in){
  ThmBody arg=view(get_thm(in)->y,sets.In);
  Symbol x=arg.x,S=arg.y,g=get_thm(in)->x;
  if(S==boolean.False)
    return contradict(fol_rewrite(in,set_empty(x)),truth(g,proof_symm(bool_evaluate(neg(boolean.False)))),d->target);
  ThmBody cell=*get_thm(theory_node(S).definition);
  if(cell.f==sets.Singleton){
    Theorem eq=fol_rewrite(in,set_singleton_membership(x,cell.x));
    if(d->mode!=SN_OLD&&d->mode!=SN_NEW)return sn_leaf(d,eq);
    Theorem sides=sn_orient(d->c->s,eq);
    ThmBody row=view(get_thm(sides)->y,boolean.Or);
    return logic_or_cases(sides,sn_leaf(d,sc_right(logic_assume(both(g,row.x)))),
      sn_leaf(d,sc_right(logic_assume(both(g,row.y)))));
  }
  if(cell.f==require_successor(d->c->s)){
    Theorem expand=exact(g,opened(cell.f,cell.x,cell.x));
    return sn_eliminate(d,move_set(x,in,expand));
  }
  theory_require(cell.f==sets.Union2,"support of a finite chart");
  Theorem parts=fol_rewrite(in,set_union2_membership(x,cell.x,cell.y));
  Symbol l=both(g,set_in(x,cell.x)),r=both(g,set_in(x,cell.y));
  return logic_or_cases(parts,sn_eliminate(d,sc_right(logic_assume(l))),sn_eliminate(d,sc_right(logic_assume(r))));
}
static Theorem sn_all(StockChart*c,SnCase mode,Symbol domain,Symbol predicate){
  Symbol b=context.Bvar0,x=mode==SN_OLD||mode==SN_NEW?set_upair(p0(b),p1(b)):b;
  Symbol all=quant_all_implies(set_in(x,ctx_lift(domain)),predicate);
  Symbol w=fol_witness(all,false);
  ThmBody row=split_test(all,w);
  SnElimination d={c,mode,predicate,row.y};
  Theorem in=sc_right(logic_assume(both(boolean.True,row.x)));
  if(mode==SN_TAIL)in=move_set(w,in,exact(get_thm(in)->x,stock_size(c->s,c->p.hRest)));
  Theorem checked=sn_eliminate(&d,in);
  return fol_all_intro(all,logic_curry(checked));
}
static Theorem sn_vertices(StockChart*c){
  Symbol b=context.Bvar0,a=term(c->at,ctx_lift(c->h),b);
  Theorem f=sn_all(c,SN_FORWARD,c->D,set_in(a,ctx_lift(c->S)));
  Theorem g=sn_all(c,SN_INVERSE,c->D,both(neg(eq_value(a,ctx_lift(c->z))),
    eq_value(term(c->at,ctx_lift(c->inv),a),b)));
  Symbol norm=require_to_list(c->s),len=require_list_length(c->s);
  Symbol r=c->p.hRest,v=c->p.kRest,u=term(c->at,ctx_lift(unary(norm,r)),b);
  Symbol p=both(set_in(u,ctx_lift(c->D)),eq_value(term(c->at,ctx_lift(c->h),u),term(c->at,ctx_lift(unary(norm,v)),b)));
  Theorem tail=sn_all(c,SN_TAIL,unary(len,r),p);
  Theorem size=proof_trans(stock_size(c->s,r),proof_symm(stock_size(c->s,v)));
  return sc_join(f,sc_join(g,sc_join(exact(boolean.True,size),tail)));
}
static bool sn_match(Symbol a,Symbol b,Symbol x,Symbol y){return (a==x&&b==y)||(a==y&&b==x);}
static Symbol sn_or(Symbol a,Symbol b){return term(boolean.Or,a,b);}
static Theorem sn_neither(StockChart*c,Symbol a,Symbol b){
  Symbol test=set_in(set_upair(a,b),c->p.Marked),g=both(boolean.True,test);
  Symbol u=c->p.h0,v=c->p.h1,r=a!=u&&a!=v?a:b;
  Symbol e=set_upair(a,b),mark=set_upair(u,v);
  ThmBody set=view(c->p.Marked,sets.Union2);
  theory_require(set.x==boolean.False&&set.y==set_singleton(mark),"oriented shared mark");
  Theorem alternatives=fol_rewrite(sc_right(logic_assume(g)),set_insert_membership(e,boolean.False,mark));
  Symbol l=both(g,set_in(e,boolean.False)),h=both(g,eq_value(e,mark));
  Theorem left=fol_rewrite(sc_right(logic_assume(l)),set_empty(e));
  Theorem hit=move_set(r,logic_weaken(h,sn_in_pair(a,b,r==b)),sc_right(logic_assume(h)));
  Theorem possibilities=fol_rewrite(hit,set_upair_membership(r,u,v));
  Symbol f=both(h,eq_value(r,u)),k=both(h,eq_value(r,v));
  Theorem noU=contradict(sc_right(logic_assume(f)),logic_weaken(f,sn_neq(c->s,r,u)),boolean.False);
  Theorem noV=contradict(sc_right(logic_assume(k)),logic_weaken(k,sn_neq(c->s,r,v)),boolean.False);
  Theorem nope=reject(test,logic_or_cases(alternatives,left,logic_or_cases(possibilities,noU,noV)));
  Theorem change=fol_object_congruence(c->markEq,neg(set_in(ctx_lift(e),context.Bvar0)));
  return rewrite(nope,logic_eq_symmetry(change));
}
static Theorem sn_marks(StockChart*c,Symbol a,Symbol b,Symbol u,Symbol v){
  Symbol g=boolean.True;
  Symbol l=set_in(set_upair(a,b),c->mark),r=set_in(set_upair(u,v),c->mark);
  if(l==r)return sn_refl(l);
  Theorem noL=sn_neither(c,a,b),noR=sn_neither(c,u,v);
  Symbol gl=both(g,l),gr=both(g,r);
  Theorem f=contradict(sc_right(logic_assume(gl)),logic_weaken(gl,noL),r);
  Theorem t=contradict(sc_right(logic_assume(gr)),logic_weaken(gr,noR),l);
  return logic_equivalence(logic_curry(f),logic_curry(t));
}
static Symbol sn_image(StockChart*c,Symbol x){return term(c->at,c->h,x);}
static Symbol sn_tips(StockChart*c,Symbol a){
  return sn_or(eq_value(a,sn_image(c,c->x)),sn_or(eq_value(a,sn_image(c,c->y)),eq_value(a,sn_image(c,c->w))));
}
static Theorem sn_tip(StockChart*c,Symbol a){
  int i=sn_index(c,1,a);
  Theorem t=logic_eq_symmetry(c->values[0][i]);
  Symbol b=c->name[0][i];
  theory_require(b==c->x||b==c->y||b==c->w,"third corner of boundary triangle");
  ThmBody choices=view(sn_tips(c,a),boolean.Or),last=view(choices.y,boolean.Or);
  if(b==c->x)return logic_or_intro(t,choices.y,false);
  Theorem either=logic_or_intro(t,b==c->y?last.y:last.x,b==c->w);
  return logic_or_intro(either,choices.x,true);
}
static Symbol sn_incident(StockChart*c,Symbol a,Symbol b){
  Symbol i=both(eq_value(a,c->z),sn_tips(c,b)),j=both(eq_value(b,c->z),sn_tips(c,a));
  return both(neg(set_in(set_upair(a,b),c->mark)),sn_or(i,j));
}
static Symbol sn_old_image(StockChart*c,Symbol a,Symbol b){
  Symbol prior=set_upair(term(c->at,c->inv,a),term(c->at,c->inv,b));
  return both(both(neg(eq_value(a,c->z)),neg(eq_value(b,c->z))),
    both(set_in(prior,c->E),eq_value(set_in(prior,c->mark),set_in(set_upair(a,b),c->mark))));
}
static Symbol sn_split(StockChart*c,Symbol u,Symbol v){
  return sn_or(both(eq_value(u,c->x),eq_value(v,c->y)),both(eq_value(u,c->y),eq_value(v,c->x)));
}
static Theorem sn_incidence(StockChart*c,Symbol u,Symbol v,bool old){
  Symbol domain=old?c->D:c->S;
  Theorem typed=sc_join(sn_member(u,domain),sn_member(v,domain));
  if(!old&&(u==c->z||v==c->z)){
    ThmBody opts=view(view(sn_incident(c,u,v),boolean.And).y,boolean.Or);
    Theorem found=sc_join(sn_refl(c->z),sn_tip(c,u==c->z?v:u));
    Theorem positive=sc_join(sn_neither(c,u,v),logic_or_intro(found,u==c->z?opts.y:opts.x,v==c->z));
    return sc_join(typed,logic_or_intro(positive,sn_old_image(c,u,v),true));
  }
  int d=old?0:1,i=sn_index(c,d,u),j=sn_index(c,d,v);
  Symbol a=c->name[1-d][i],b=c->name[1-d][j];
  Theorem ends=tc_binary(sets.Upair,c->values[d][i],c->values[d][j]);
  if(old&&sn_match(u,v,c->x,c->y)){
    ThmBody opts=view(sn_split(c,u,v),boolean.Or);
    Theorem hit=logic_or_intro(sc_join(sn_refl(u),sn_refl(v)),u==c->x?opts.y:opts.x,u==c->y);
    Symbol edge=set_upair(sn_image(c,u),sn_image(c,v));
    return sc_join(typed,logic_or_intro(hit,set_in(edge,c->F),true));
  }
  Symbol other=old?c->F:c->E;
  Theorem carried=move_point(other,sn_edge(a,b,other),logic_eq_symmetry(ends));
  if(old)return sc_join(typed,logic_or_intro(carried,sn_split(c,u,v),false));
  Theorem agreed=chain(logic_eq_argument(sets.In,ends,c->mark,false),sn_marks(c,a,b,u,v));
  Theorem away=sc_join(sn_neq(c->s,u,c->z),sn_neq(c->s,v,c->z));
  Theorem pre=sc_join(away,sc_join(carried,agreed));
  return sc_join(typed,logic_or_intro(pre,sn_incident(c,u,v),false));
}
static Theorem sn_edges(StockChart*c,bool old){
  Symbol b=context.Bvar0,u=p0(b),v=p1(b),d=ctx_lift(old?c->D:c->S);
  Symbol at=c->at,h=ctx_lift(c->h),x=ctx_lift(c->x),y=ctx_lift(c->y),z=ctx_lift(c->z),w=ctx_lift(c->w);
  Symbol m=ctx_lift(c->mark),e=ctx_lift(c->E),f=ctx_lift(c->F),inv=ctx_lift(c->inv);
  Symbol typed=both(set_in(u,d),set_in(v,d)),edge=set_upair(u,v);
  Symbol alt=sn_or(both(eq_value(u,x),eq_value(v,y)),both(eq_value(u,y),eq_value(v,x)));
  Symbol inherited=set_in(set_upair(term(at,h,u),term(at,h,v)),f);
  if(old)return sn_all(c,SN_OLD,c->E,both(typed,sn_or(inherited,alt)));
  Symbol prev=set_upair(term(at,inv,u),term(at,inv,v));
  Symbol pre=both(both(neg(eq_value(u,z)),neg(eq_value(v,z))),
    both(set_in(prev,e),eq_value(set_in(prev,m),set_in(edge,m))));
  Symbol hx=term(at,h,x),hy=term(at,h,y),hw=term(at,h,w);
  Symbol i=both(eq_value(u,z),sn_or(eq_value(v,hx),sn_or(eq_value(v,hy),eq_value(v,hw))));
  Symbol j=both(eq_value(v,z),sn_or(eq_value(u,hx),sn_or(eq_value(u,hy),eq_value(u,hw))));
  Symbol inc=both(neg(set_in(edge,m)),sn_or(i,j));
  return sn_all(c,SN_NEW,c->F,both(typed,sn_or(pre,inc)));
}
static Symbol sn_payload(Symbol code,Symbol marks){
  Symbol z=boolean.False;
  return pair(z,pair(z,pair(z,pair(code,marks))));
}
static Theorem sn_join(StockChart*c,Symbol goal){
  DefinitionState*s=c->s;StockPair p=c->p;
  ThmBody law=view(goal,boolean.Impl);Symbol g=law.x,one=boolean.True;
  Theorem input=logic_assume(g),validH=sc_left(sc_left(input)),validK=sc_right(sc_left(input));
  Theorem graphs=fact(s,"triangle-stock-graphs",X,Y,one),rings=fact(s,"triangle-stock-rings",X,Y,one);
  c->mark=unary(four_color_encoding_require(s,AD_CONTRACT_SET),p.Marks);
  c->markEq=sc_left(graphs);
  Theorem H=truth(g,logic_close(sc_left(sc_right(graphs)))),K=truth(g,logic_close(sc_right(sc_right(graphs))));
  Theorem simple=sc_left(open_fact(validH,opened(require_diagram_code_valid(s),p.hCode,p.hCode)));
  simple=rewrite(simple,fol_object_congruence(H,unary(require_simple_graph(s),context.Bvar0)));
  Theorem points=sn_vertices(c);
  Theorem endpoints=sc_join(c->typed[0][5],c->typed[0][7]);
  Theorem align=sc_join(endpoints,sc_right(sc_right(points)));
  Theorem forward=sc_join(sc_left(points),sc_join(sn_edges(c,true),align));
  Theorem imp=truth(g,logic_close(forward));
  Theorem chart=sc_join(sc_join(simple,sc_left(imp)),sc_right(imp));
  Theorem zw=sc_join(sn_member(c->z,c->S),sn_member(c->w,c->D));
  Theorem back=sc_join(zw,sc_join(sc_left(sc_right(points)),sn_edges(c,false)));
  Theorem chord=sc_join(sn_edge(c->x,c->y,c->E),sn_neither(c,c->x,c->y));
  Theorem geometry=sc_join(chart,truth(g,logic_close(sc_join(back,chord))));
  Symbol len=require_list_length(s),go=require_list_rotate_by(s),cons=require_list_cons(s);
  Symbol i=unary(len,p.hHead),j=unary(len,p.kHead);
  Theorem small=sc_join(sc_join(validH,H),sc_join(list(s,"list-length-natural",p.hHead,Y,g),truth(g,logic_close(sc_left(rings)))));
  Theorem y=sc_under(c->values[0][7],cons,p.kRest,false);
  Theorem z=sc_under(y,cons,c->z,true);
  Theorem cut=tc_binary(cons,c->values[0][5],z);
  Theorem largeRing=chain(sc_right(rings),logic_eq_symmetry(sc_under(cut,go,j,false)));
  Theorem large=sc_join(sc_join(validK,K),sc_join(list(s,"list-length-natural",p.kHead,Y,g),truth(g,logic_close(largeRing))));
  Symbol a=sn_payload(p.hCode,p.Marks),b=sn_payload(p.kCode,p.Marks);
  Symbol disks=pair(pair(c->H,c->K),pair(pair(c->x,c->y),pair(c->z,pair(c->h,pair(p.hRest,p.kRest)))));
  Symbol guards=pair(pair(pair(a,X),pair(b,Y)),pair(pair(i,j),pair(c->inv,c->w)));
  Symbol cand=require_encoding_color_candidates(s);
  Theorem lo=proof_diagonal_congruence(boolean.Not,opened(cand,a,X));
  Theorem hi=proof_diagonal_congruence(boolean.Not,opened(cand,b,Y));
  Theorem upper=fol_rewrite_reverse(fol_align_conclusion(sc_right(input),get_thm(hi)->f),hi);
  Theorem premise=sc_join(geometry,sc_join(sc_join(small,large),upper));
  Theorem result=apply(fact(s,"diagram-triangle-guard",disks,guards,g),premise);
  result=fol_rewrite(fol_align_conclusion(result,get_thm(lo)->out),lo);
  return fol_align_conclusion(result,law.y);
}
static Theorem stock_guard_proof(DefinitionState*s,Symbol goal){
  FolOperator extra[]={{require_list_rotate_by(s),0,2},{require_list_map(s),2,2},
    {require_diagram_code_ring(s),0,1},{require_list_concat(s),0,2},{sets.Union2,0,2},{sets.Singleton,0,1},
    {require_diagram_code_valid(s),0,1},{require_diagram_code_graph(s),0,1},
    {require_diagram_color_candidate(s),0,2},{require_encoding_color_candidates(s),0,2},
    {four_color_encoding_require(s,AD_CONTRACT_SET),0,1},{require_simple_graph(s),0,1}};
  FolFold f[sizeof(extra)/sizeof(*extra)];fol_operators_begin(f,sizeof(extra)/sizeof(*extra),extra);
  StockChart c;sn_init(s,&c);
  Theorem result=sn_join(&c,goal);
  fol_operators_end(f,sizeof(extra)/sizeof(*extra));return result;
}
