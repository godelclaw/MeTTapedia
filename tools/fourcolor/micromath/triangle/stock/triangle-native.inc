static void stock_prepare(DefinitionState*s){
  (void)list_cons_image(s,X,Y);
  (void)set(s,"nat-zero",X,Y,boolean.True);
  (void)set(s,"nat-successor",X,Y,boolean.True);
  (void)set(s,"membership-irreflexive",X,Y,boolean.True);
  (void)arithmetic(s,"to-nat-identity",X,Y,boolean.True);
  const char*names[]={"list-cons-valid","list-empty","to-list-identity","list-cons-concat",
    "list-concat-empty-left","list-length-normalized","list-map-cons","list-map-empty",
    "list-length-empty","list-cons-head","list-cons-tail-value","list-cons-length"};
  for(unsigned i=0;i<sizeof(names)/sizeof(*names);i++)(void)list_truth(s,names[i],X,Y);
  (void)four_color_finitary_fact(s,"ring-rotate-concat",X,Y);
}
static Theorem stock_valid(DefinitionState*s,Symbol t,Symbol g){
  if(t==boolean.False)return list(s,"list-empty",X,Y,g);
  ThmBody step=view(t,require_list_cons(s));
  return list(s,"list-cons-valid",step.x,step.y,g);
}
static Theorem stock_concat(DefinitionState*s,Symbol a,Symbol b,Symbol g){
  if(a==boolean.False){
    Theorem base=list(s,"list-concat-empty-left",b,Y,g);
    return chain(base,list_identity(s,b,stock_valid(s,b,g)));
  }
  Symbol cons=require_list_cons(s);
  ThmBody step=view(a,cons);
  Theorem unfold=list(s,"list-cons-concat",pair(step.x,step.y),b,g);
  return chain(unfold,sc_under(stock_concat(s,step.y,b,g),cons,step.x,true));
}
static Theorem stock_turn(DefinitionState*s,Symbol head,Symbol tail,Symbol g){
  Symbol n=unary(require_list_length(s),head);
  Theorem code=apply(fact(s,"ring-rotate-concat",head,tail,g),stock_valid(s,head,g));
  Theorem start=stock_concat(s,head,tail,g),end=stock_concat(s,tail,head,g);
  return chain(chain(sc_under(logic_eq_symmetry(start),require_list_rotate_by(s),n,false),code),end);
}
static Theorem stock_map(DefinitionState*s,Symbol groups,Symbol body,Symbol g){
  if(groups==boolean.False)return list(s,"list-map-empty",X,body,g);
  Symbol cons=require_list_cons(s),map=require_list_map(s);
  ThmBody step=view(groups,cons),row=view(step.x,boolean.Pair);
  Symbol name=pair(boolean.True,row.x);
  Theorem pass=list(s,"list-map-cons",pair(step.x,step.y),body,g);
  pass=fol_align_conclusion(pass,eq_value(term(map,groups,body),term(cons,name,term(map,step.y,body))));
  return chain(pass,sc_under(stock_map(s,step.y,body,g),cons,name,true));
}
static Theorem stock_ring(DefinitionState*s,Symbol code,Symbol g){
  Symbol groups=view(view(code,boolean.Pair).y,boolean.Pair).x;
  Symbol B=context.Bvar0,norm=require_to_list(s),at=require_graph_apply(s),fn=require_function_graph(s);
  Symbol action=pair(boolean.True,p0(B));
  Symbol body=pair(boolean.True,p0(term(at,ctx_lift(unary(norm,groups)),B)));
  Theorem def=opened(require_diagram_code_ring(s),code,code);
  Theorem mapping=opened(require_list_map(s),groups,action);
  mapping=proof_trans(mapping,fol_equal(get_thm(mapping)->f,term(fn,unary(require_list_length(s),groups),body)));
  Theorem size=exact(g,list_equation(s,"list-length-normalized",groups,Y));
  Theorem rename=fol_object_congruence(size,term(fn,B,ctx_comp(body,ctx_keep(context.Tail))));
  Theorem asMap=chain(chain(exact(g,def),rename),logic_eq_symmetry(exact(g,mapping)));
  return chain(asMap,stock_map(s,groups,action,g));
}
static Theorem stock_rings_proof(DefinitionState*s,Symbol goal){
  FolOperator extra[]={{require_list_rotate_by(s),0,2},{require_list_map(s),2,2},
    {require_diagram_code_ring(s),0,1},{require_list_concat(s),0,2}};
  FolFold f[sizeof(extra)/sizeof(*extra)];fol_operators_begin(f,sizeof(extra)/sizeof(*extra),extra);
  StockPair p=stock_pair(s);Symbol g=boolean.True;
  Theorem a=stock_ring(s,p.hCode,g),b=stock_ring(s,p.kCode,g);
  Theorem turn=stock_turn(s,p.hHead,p.hTail,g);
  Theorem small=chain(sc_under(a,require_list_rotate_by(s),unary(require_list_length(s),p.hHead),false),turn);
  Theorem large=chain(b,logic_eq_symmetry(stock_turn(s,p.kHead,p.kTail,g)));
  Theorem result=logic_close(fol_align_conclusion(sc_join(small,large),goal));
  fol_operators_end(f,sizeof(extra)/sizeof(*extra));return result;
}

/* Closed evaluations in the same list, set and graph language as the checker. */
static Theorem stock_eq(Theorem t){
  ThmBody e=view(get_thm(t)->y,equality_axioms.Eq);
  return proof_equation(eq_eliminate(proof_as_application(logic_close(t),equality_axioms.Eq,e.x,e.y)));
}
static Theorem stock_flat(DefinitionState*s,Symbol t){
  if(t==boolean.False)return proof_refl(t);
  Symbol cons=require_list_cons(s),cat=require_list_concat(s);
  ThmBody step=*get_thm(theory_node(t).definition);
  if(step.f==cons)return proof_congruence(cons,proof_refl(step.x),stock_flat(s,step.y));
  theory_require(step.f==cat,"disk list shape");
  Theorem left=stock_flat(s,step.x),right=stock_flat(s,step.y);
  Theorem joined=stock_eq(stock_concat(s,get_thm(left)->f,get_thm(right)->f,boolean.True));
  return proof_trans(proof_congruence(cat,left,right),joined);
}
static Theorem stock_identity(DefinitionState*s,Symbol t){
  return stock_eq(list_identity(s,t,stock_valid(s,t,boolean.True)));
}
static Theorem stock_normal(DefinitionState*s,Symbol t){
  Theorem flat=stock_flat(s,t);
  return proof_trans(proof_diagonal_congruence(require_to_list(s),flat),stock_identity(s,get_thm(flat)->f));
}
static Theorem stock_range(DefinitionState*s,Symbol t){
  Symbol op=require_function_image(s);
  if(t==boolean.False)return proof_trans(opened(op,t,t),set_image_empty(p1(context.Bvar0)));
  ThmBody step=view(t,require_list_cons(s));
  Theorem tail=proof_trans(proof_diagonal_congruence(op,stock_identity(s,step.y)),stock_range(s,step.y));
  Theorem insert=list_cons_image(s,step.x,step.y);
  Symbol single=set_singleton(step.x);
  return proof_trans(proof_trans(insert,set_lattice_commutative(true,single,get_thm(tail)->out)),
    proof_congruence(sets.Union2,tail,proof_refl(single)));
}
static Theorem stock_values(DefinitionState*s,Theorem t){
  return proof_trans(proof_diagonal_congruence(require_function_image(s),t),stock_range(s,get_thm(t)->f));
}
static Theorem stock_map_edges(DefinitionState*s,Symbol domain,Symbol body,bool groups){
  if(domain==boolean.False)return groups?set_iunion_empty(body):set_image_empty(body);
  ThmBody node=view(domain,sets.Union2);
  Symbol x=view(node.y,sets.Singleton).x;
  Theorem step=groups?set_iunion_insert(node.x,body,x):set_image_insert(node.x,body,x);
  Theorem tail=stock_map_edges(s,node.x,body,groups);
  Theorem entry=fol_value(x,body);
  if(groups){
    ThmBody row=view(x,boolean.Pair);
    Symbol inner=set_upair(pair(boolean.True,ctx_lift(row.x)),pair(boolean.False,context.Bvar0));
    Theorem range=stock_values(s,stock_normal(s,row.y));
    Theorem sub=proof_congruence(sets.Image,range,proof_refl(inner));
    entry=proof_trans(entry,fol_equal(get_thm(entry)->f,get_thm(sub)->out));
    entry=proof_trans(proof_trans(entry,sub),stock_map_edges(s,get_thm(range)->f,inner,false));
  }else entry=proof_diagonal_congruence(sets.Singleton,entry);
  return proof_trans(step,proof_congruence(sets.Union2,tail,entry));
}
static Theorem stock_table(DefinitionState*s,Symbol listCode,Symbol body,bool groups){
  Theorem range=stock_values(s,stock_normal(s,listCode));
  Theorem expand=proof_congruence(groups?sets.Iunion:sets.Image,range,proof_refl(body));
  return proof_trans(expand,stock_map_edges(s,get_thm(range)->f,body,groups));
}
static Theorem stock_read(Symbol op,Symbol code,Theorem t){
  Theorem def=opened(op,code,code);
  return exact(boolean.True,proof_trans(proof_trans(def,fol_equal(get_thm(def)->f,get_thm(t)->out)),t));
}
static Theorem stock_disk(DefinitionState*s,Symbol code){
  ThmBody parts=view(code,boolean.Pair),rest=view(parts.y,boolean.Pair);
  Symbol b=context.Bvar0;
  Theorem names=stock_table(s,rest.y,pair(boolean.False,b),false);
  Theorem rim=stock_values(s,stock_eq(stock_ring(s,code,boolean.True)));
  Theorem vertices=stock_read(require_diagram_code_vertices(s),code,proof_congruence(sets.Union2,names,rim));
  Symbol body=set_upair(pair(boolean.False,p0(b)),pair(boolean.False,p1(b)));
  Theorem inner=stock_read(require_diagram_code_interior_edges(s),code,stock_table(s,parts.x,body,false));
  Symbol groups=set_image(unary(require_function_image(s),unary(require_to_list(s),p1(b))),
    set_upair(pair(boolean.True,p0(ctx_lift(b))),pair(boolean.False,b)));
  Theorem cross=stock_read(require_diagram_code_cross_edges(s),code,stock_table(s,rest.x,groups,true));
  return sc_join(vertices,sc_join(inner,cross));
}
static Theorem stock_interiors_proof(DefinitionState*s,Symbol goal){
  FolOperator extra[]={{require_list_map(s),2,2},{require_diagram_code_ring(s),0,1},{require_list_concat(s),0,2},
    {sets.Union2,0,2},{sets.Singleton,0,1}};
  FolFold f[sizeof(extra)/sizeof(*extra)];fol_operators_begin(f,sizeof(extra)/sizeof(*extra),extra);
  StockPair p=stock_pair(s);Symbol b=context.Bvar0;
  Theorem edges=stock_table(s,p.Marks,set_upair(p0(b),p1(b)),false);
  Theorem mark=stock_read(four_color_encoding_require(s,AD_CONTRACT_SET),p.Marks,edges);
  Theorem bothDisks=sc_join(stock_disk(s,p.hCode),stock_disk(s,p.kCode));
  Theorem result=logic_close(fol_align_conclusion(sc_join(mark,bothDisks),goal));
  fol_operators_end(f,sizeof(extra)/sizeof(*extra));return result;
}

/* The ring is an actual function on a von Neumann ordinal. Compute the
 * indices, every application and the wrap at its last edge in the logic. */
static Theorem stock_nat(DefinitionState*s,Symbol n){
  if(n==boolean.False)return set(s,"nat-zero",X,Y,boolean.True);
  Symbol prev=view(n,require_successor(s)).x;
  return apply(set(s,"nat-successor",prev,Y,boolean.True),stock_nat(s,prev));
}
static Theorem stock_next(DefinitionState*s,Symbol n){
  return stock_eq(successor_natural_view(s,n,stock_nat(s,n)));
}
static Theorem stock_lt(DefinitionState*s,Symbol i,Symbol n){
  Symbol prev=view(n,require_successor(s)).x;
  Theorem proof=i==prev?logic_or_intro(truth(boolean.True,eq_reflexive(i)),set_in(i,prev),true):
    logic_or_intro(stock_lt(s,i,prev),eq_value(i,prev),false);
  proof=fol_rewrite_reverse(proof,set_insert_membership(i,prev,prev));
  return move_set(i,proof,logic_eq_symmetry(exact(boolean.True,opened(require_successor(s),prev,prev))));
}
static Theorem stock_size(DefinitionState*s,Symbol t){
  if(t==boolean.False)return list_equation(s,"list-length-empty",X,Y);
  ThmBody step=view(t,require_list_cons(s));
  Theorem old=stock_size(s,step.y);
  Theorem length=list_equation(s,"list-cons-length",step.x,step.y);
  return proof_trans(length,proof_trans(proof_diagonal_congruence(require_natural_successor(s),old),
    stock_next(s,get_thm(old)->f)));
}
static Theorem stock_at(DefinitionState*s,Symbol row,Symbol i){
  ThmBody step=view(row,require_list_cons(s));
  if(i==boolean.False)return list_equation(s,"list-cons-head",step.x,step.y);
  Symbol j=view(i,require_successor(s)).x;
  Theorem n=stock_size(s,step.y);
  Theorem bound=move_set(j,stock_lt(s,j,get_thm(n)->f),logic_eq_symmetry(exact(boolean.True,n)));
  Theorem shifted=apply(list(s,"list-cons-tail-value",pair(step.x,step.y),j,boolean.True),bound);
  Theorem clean=proof_congruence(require_graph_apply(s),stock_identity(s,step.y),proof_refl(j));
  return proof_trans(stock_eq(shifted),proof_trans(clean,stock_at(s,step.y,j)));
}
static Theorem stock_cycle(DefinitionState*s,Symbol row,Symbol n,Symbol prefix,Symbol body){
  if(prefix==boolean.False)return set_image_empty(body);
  Symbol i=view(prefix,require_successor(s)).x,at=require_graph_apply(s);
  Theorem before=stock_cycle(s,row,n,i,body);
  Theorem added=proof_trans(proof_congruence(sets.Image,opened(require_successor(s),i,i),proof_refl(body)),
    set_image_insert(i,body,i));
  Theorem endpoint=fol_value(i,body);
  Theorem next=stock_next(s,i),eq=proof_congruence(equality_axioms.Eq,next,proof_refl(n));
  Theorem zero=proof_refl(boolean.False),index=ite_rewrite(eq,zero,next);
  Symbol test=eq_value(prefix,n);
  Theorem flag;
  if(prefix==n)flag=truth(boolean.True,eq_reflexive(n));
  else {
    Symbol h=both(boolean.True,test);
    Theorem self=move_point(n,logic_weaken(h,stock_lt(s,prefix,n)),sc_right(logic_assume(h)));
    flag=reject(test,contradict(self,set(s,"membership-irreflexive",n,Y,h),boolean.False));
  }
  Theorem choose=four_color_walkup_choose(test,boolean.False,prefix,prefix==n,flag);
  index=proof_trans(index,stock_eq(choose));
  Theorem right=proof_trans(proof_congruence(at,proof_refl(row),index),stock_at(s,row,get_thm(index)->f));
  Theorem edge=proof_congruence(sets.Upair,stock_at(s,row,i),right);
  endpoint=proof_trans(proof_trans(endpoint,fol_equal(get_thm(endpoint)->f,get_thm(edge)->out)),edge);
  return proof_trans(added,proof_congruence(sets.Union2,before,proof_diagonal_congruence(sets.Singleton,endpoint)));
}
static Theorem stock_boundary(DefinitionState*s,Symbol code){
  Theorem raw=stock_eq(stock_ring(s,code,boolean.True));
  Symbol r=get_thm(raw)->f,b=context.Bvar0,at=require_graph_apply(s);
  Theorem len=stock_size(s,r);
  Symbol n=get_thm(len)->f,j=unary(require_natural_successor(s),b);
  Symbol body=set_upair(term(at,ctx_lift(r),b),term(at,ctx_lift(r),ite(eq_value(j,ctx_lift(n)),boolean.False,j)));
  Theorem edges=stock_cycle(s,r,n,n,body);
  Symbol def=require_diagram_code_boundary_edges(s),size=require_list_length(s);
  Symbol z=ctx_lift(b),nr=unary(size,b);
  Symbol form=set_image(nr,set_upair(term(at,z,b),term(at,z,ite(eq_value(j,ctx_lift(nr)),boolean.False,j))));
  Theorem expand=fol_object_congruence(exact(boolean.True,raw),form);
  Symbol v=ctx_lift(r);
  Symbol names=set_image(b,set_upair(term(at,v,b),term(at,v,ite(eq_value(j,z),boolean.False,j))));
  Theorem count=fol_object_congruence(exact(boolean.True,len),names);
  return stock_eq(chain(chain(chain(exact(boolean.True,opened(def,code,code)),expand),count),exact(boolean.True,edges)));
}
static Theorem stock_graph(DefinitionState*s,Symbol code){
  Theorem old=stock_disk(s,code),edges=sc_right(old);
  Theorem end=proof_congruence(sets.Union2,stock_eq(sc_right(edges)),stock_boundary(s,code));
  Theorem all=proof_congruence(sets.Union2,stock_eq(sc_left(edges)),end);
  Theorem graph=proof_congruence(boolean.Pair,stock_eq(sc_left(old)),all);
  return stock_read(require_diagram_code_graph(s),code,graph);
}
static Theorem stock_graphs_proof(DefinitionState*s,Symbol goal){
  FolOperator extra[]={{require_list_map(s),2,2},{require_diagram_code_ring(s),0,1},{require_list_concat(s),0,2},
    {sets.Union2,0,2},{sets.Singleton,0,1}};
  FolFold f[sizeof(extra)/sizeof(*extra)];fol_operators_begin(f,sizeof(extra)/sizeof(*extra),extra);
  StockPair p=stock_pair(s);Symbol b=context.Bvar0;
  Theorem edges=stock_table(s,p.Marks,set_upair(p0(b),p1(b)),false);
  Theorem mark=stock_read(four_color_encoding_require(s,AD_CONTRACT_SET),p.Marks,edges);
  Theorem bothDisks=sc_join(stock_graph(s,p.hCode),stock_graph(s,p.kCode));
  Theorem result=logic_close(fol_align_conclusion(sc_join(mark,bothDisks),goal));
  fol_operators_end(f,sizeof(extra)/sizeof(*extra));return result;
}
