/* Relate the exact candidate predicate of the occurrence checker to
 * a universal positive repair premise. The palette order is arbitrary. */
static void tg_prepare(DefinitionState*s){
  (void)four_color_finitary_fact(s,"encoding-occurrence-normalize-candidate",X,Y);
}
static Theorem tg_repair(DefinitionState*s,Theorem input,Symbol goal){
  Symbol g=get_thm(input)->x,code=p0(p1(p1(p1(X)))),decode=require_diagram_decode(s);
  Symbol codeGood=require_diagram_code_good(s),candidate=require_diagram_color_candidate(s);
  Symbol candidates=require_encoding_color_candidates(s),trace=require_diagram_trace(s);
  FolOperator extra[]={{require_diagram_code_valid(s),0,1},{require_diagram_code_graph(s),0,1},
    {require_diagram_code_ring(s),0,1},{decode,0,1},{trace,0,2},{require_graph_contract_coloring(s),0,2},
    {codeGood,0,2},{require_diagram_good_at_trace(s),0,2},{candidates,0,2},{candidate,0,2},
    {require_palette_normal(s),0,2},{four_color_encoding_require(s,AD_CONTRACT_SET),0,1}};
  FolFold f[sizeof(extra)/sizeof(*extra)];fol_operators_begin(f,sizeof(extra)/sizeof(*extra),extra);
  ThmBody sides=view(goal,equality_axioms.Eq);
  Symbol n=both(g,sides.x),k=fol_witness(sides.y,false);
  ThmBody row=split_test(sides.y,k);
  Symbol h=both(n,row.x),t=term(trace,unary(decode,code),k);
  Symbol test=term(codeGood,code,t),yes=both(h,test),no=both(h,neg(test));
  Theorem ready=sc_right(logic_assume(h));
  Theorem ok=open_fact(sc_right(logic_assume(yes)),opened(codeGood,code,t));
  Theorem direct=apply(ok,sc_join(logic_weaken(yes,input),logic_weaken(yes,sc_right(ready))));
  Theorem premise=sc_join(logic_weaken(no,input),sc_join(logic_weaken(no,sc_left(ready)),
    sc_join(logic_weaken(no,sc_right(ready)),sc_right(logic_assume(no)))));
  Theorem bad=apply(fact(s,"encoding-occurrence-normalize-candidate",pair(X,k),Y,no),premise);
  Theorem impossible=contradict(bad,logic_weaken(no,sc_right(logic_assume(n))),row.y);
  Theorem perInput=cases(h,test,fol_align_conclusion(direct,row.y),impossible);
  Theorem forward=logic_curry(fol_all_intro(sides.y,logic_curry(perInput)));

  Symbol a=both(g,sides.y),claim=term(candidates,X,Y),b=both(a,claim);
  Theorem found=open_fact(sc_right(logic_assume(b)),opened(candidates,X,Y));
  Symbol w=fol_witness(get_thm(found)->y,true);
  Theorem example=fol_exists_eliminate(found);
  ThmBody args=view(get_thm(example)->y,candidate);
  Theorem facts=open_fact(example,opened(candidate,args.x,w));
  Theorem contract=sc_left(sc_right(facts)),tail=sc_right(sc_right(sc_right(facts)));
  Theorem all=logic_weaken(b,sc_right(logic_assume(a)));
  Theorem positive=apply(fol_all_eliminate(all,w),sc_join(contract,sc_left(tail)));
  Symbol actual=term(trace,unary(decode,code),w);
  Theorem def=opened(codeGood,code,actual);
  Symbol antecedent=view(get_thm(def)->f,boolean.Impl).x;
  Theorem repaired=logic_curry(logic_weaken(both(b,antecedent),positive));
  Theorem named=fol_rewrite_reverse(fol_align_conclusion(repaired,get_thm(def)->f),def);
  Theorem backward=logic_curry(reject(claim,contradict(named,sc_right(tail),boolean.False)));
  Theorem result=logic_equivalence(forward,backward);
  fol_operators_end(f,sizeof(extra)/sizeof(*extra));return result;
}

/* The sole repair premise is absence of bad normalized candidates on
 * the parent. Both graph alignments and all marked edges are explicit. */
static void tg_combine_prepare(DefinitionState*s){
  const char*names[]={"diagram-turn-by","diagram-triangle-contract","diagram-guard-repair"};
  for(unsigned i=0;i<sizeof(names)/sizeof(*names);i++)(void)four_color_finitary_fact(s,names[i],X,Y);
}
static Theorem tg_change_graph(DefinitionState*s,Symbol ring,Symbol marks,Theorem law,Theorem eq){
  Symbol b=context.Bvar0;
  return rewrite(law,fol_object_congruence(eq,turn_positive(s,b,ctx_lift(ring),ctx_lift(marks))));
}
static Theorem tg_combine(DefinitionState*s,Theorem input){
  Symbol g=get_thm(input)->x,ring=require_diagram_code_ring(s),graph=require_diagram_code_graph(s);
  Symbol marks=four_color_encoding_require(s,AD_CONTRACT_SET),go=require_list_rotate_by(s);
  FolOperator extra[]={{require_diagram_code_valid(s),0,1},{graph,0,1},{ring,0,1},{go,0,2},
    {require_diagram_trace(s),0,2},{require_graph_contract_coloring(s),0,2},
    {require_diagram_good_at_trace(s),0,2},{require_encoding_color_candidates(s),0,2},{marks,0,1}};
  FolFold f[sizeof(extra)/sizeof(*extra)];fol_operators_begin(f,sizeof(extra)/sizeof(*extra),extra);
  Symbol lo=p0(p0(Y)),hi=p1(p0(Y)),a=p1(p1(p1(p0(lo)))),b=p1(p1(p1(p0(hi))));
  Symbol m=unary(marks,p1(a)),n=unary(marks,p1(b)),i=p0(p0(p1(Y))),k=p1(p0(p1(Y)));
  Symbol r=unary(ring,p0(a)),u=unary(ring,p0(b)),G=unary(graph,p0(a)),K=unary(graph,p0(b));
  Theorem geometry=sc_left(input),alignment=sc_left(sc_right(input));
  TriangleChart j=chart_data(s,geometry);
  Theorem small=sc_left(alignment),large=sc_right(alignment);
  Theorem upper=apply(fact(s,"diagram-guard-repair",p0(hi),p1(hi),g),sc_left(sc_left(large)));
  Theorem positive=rewrite(sc_right(sc_right(input)),upper);
  positive=fol_align_conclusion(positive,turn_positive(s,K,u,n));
  positive=tg_change_graph(s,u,n,positive,sc_right(sc_left(large)));
  positive=turn_transport(s,j.K,n,positive,sc_right(sc_right(large)));
  Theorem parent=apply(fact(s,"diagram-turn-by",j.e,pair(n,k),g),sc_join(sc_left(sc_right(large)),positive));

  Symbol all=turn_positive(s,j.H,j.R,m),old=fol_witness(all,false);
  ThmBody clause=split_test(all,old);
  Symbol h=both(g,clause.x),params=pair(pair(m,n),pair(p1(p1(Y)),old));
  Theorem ready=sc_right(logic_assume(h)),basis=logic_weaken(h,geometry);
  Theorem chart=sc_left(basis),extraGeometry=sc_left(sc_right(basis)),chord=sc_right(sc_right(basis));
  Theorem base=sc_join(chart,sc_join(extraGeometry,sc_join(chord,sc_left(ready))));
  Theorem guard=sc_join(base,sc_join(sc_right(ready),logic_weaken(h,parent)));
  Theorem repaired=apply(fact(s,"diagram-triangle-contract",X,params,h),guard);
  Theorem child=fol_all_intro(all,logic_curry(fol_align_conclusion(repaired,clause.y)));
  child=turn_transport(s,j.H,m,child,logic_eq_symmetry(sc_right(sc_right(small))));
  child=tg_change_graph(s,term(go,r,i),m,child,logic_eq_symmetry(sc_right(sc_left(small))));
  Theorem original=apply(fact(s,"diagram-turn-by",pair(G,r),pair(m,i),g),sc_join(sc_left(sc_right(small)),child));
  Theorem lower=apply(fact(s,"diagram-guard-repair",p0(lo),p1(lo),g),sc_left(sc_left(small)));
  Theorem result=rewrite(original,logic_eq_symmetry(lower));
  fol_operators_end(f,sizeof(extra)/sizeof(*extra));return result;
}
