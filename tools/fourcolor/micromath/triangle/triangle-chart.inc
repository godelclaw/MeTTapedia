/* Pull back one complete successful assignment. The new vertex can
 * have additional neighbours. Only the two edges of the split and
 * the inherited old incidences matter on the way back. */
typedef struct {
  DefinitionState *s;
  Symbol H,K,D,x,y,z,h,r,v,hx,hy,R,S,d,e,a,b,t,cons,xor,len,at,clamp,bc;
  Symbol guard,k,f;
  Theorem chart,zip,colour;
  Theorem (*oldEntry)(void*,Symbol,Theorem);
  void *entries;
} TriangleChart;
static void chart_prepare(DefinitionState*s,bool repair){
  if(repair){
    (void)four_color_finitary_fact(s,"diagram-triangle-restriction",X,Y);
    (void)four_color_finitary_fact(s,"diagram-split-projection",X,Y);
    (void)list_truth(s,"list-cons-length",X,Y);
    return;
  }
  const char *laws[]={"boundary-color-word","boundary-color-value","diagram-extension-witness",
    "color-path-trace-cyclic","color-path-trace-cons","color-path-trace-shape",
    "color-xor-associative","color-xor-cancel","color-xor-commutative","to-color-identity",
    "color-trace-list","to-color-word-identity","color-member"};
  const char *lists[]={"list-cons-valid","list-cons-equality","list-cons-normalized",
    "list-head-or-cons","list-map-cons","list-length-normalized","list-length-valid",
    "to-list-identity"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);i++)(void)four_color_finitary_fact(s,laws[i],X,Y);
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);i++)(void)list_truth(s,lists[i],X,Y);
  (void)fun_apply_range(X,Y);(void)fun_graph_function(s,X,Y);(void)fun_graph_domain(s,X,Y);
  (void)fun_graph_range_subset(s,X,Y,X);(void)fun_graph_value(s,X,Y,X);
  (void)four_color_member(s,X);
}
static TriangleChart chart_data(DefinitionState*s,Theorem input){
  Symbol H=p0(p0(X)),K=p1(p0(X)),x=p0(p0(p1(X))),y=p1(p0(p1(X))),
    z=p0(p1(p1(X))),h=p0(p1(p1(p1(X)))),tails=p1(p1(p1(p1(X)))),
    r=p0(tails),v=p1(tails),cons=require_list_cons(s),at=require_graph_apply(s);
  Symbol hx=term(at,h,x),hy=term(at,h,y),R=term(cons,x,term(cons,y,r)),
    S=term(cons,hx,term(cons,z,term(cons,hy,v)));
  TriangleChart j={.s=s,.H=H,.K=K,.D=p0(H),.x=x,.y=y,.z=z,.h=h,.r=r,.v=v,
    .hx=hx,.hy=hy,.R=R,.S=S,.d=pair(H,R),.e=pair(K,S),.a=p0(p0(Y)),.b=p1(p0(Y)),.t=p1(Y),
    .cons=cons,.xor=require_four_color_xor(s),.len=require_list_length(s),.at=at,
    .clamp=require_to_four_color(s),.bc=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),
    .guard=get_thm(input)->x,.chart=sc_left(input)};
  j.zip=sc_right(sc_right(sc_right(j.chart)));
  return j;
}
static Symbol tc_colour(const TriangleChart*j,Symbol f,Symbol x){
  return unary(j->clamp,term(j->at,f,x));
}
static Theorem tc_tail_at(Symbol i,Symbol g,void *data){
  TriangleChart*j=data;DefinitionState*s=j->s;
  Symbol B=context.Bvar0,norm=require_to_list(s),r=j->r,v=j->v;
  Theorem entry=logic_extract(g,set_in(i,unary(j->len,term(j->bc,r,j->f))));
  Theorem idx=move_set(i,entry,sc_right(fact(s,"boundary-color-word",r,j->f,g)));
  Theorem row=apply(fol_all_eliminate(logic_weaken(g,sc_right(j->zip)),i),idx);
  Theorem other=move_set(i,idx,logic_weaken(g,sc_left(j->zip)));
  Theorem left=apply(fact(s,"boundary-color-value",pair(r,j->f),i,g),
    move_set(i,idx,logic_eq_symmetry(list(s,"list-length-normalized",r,Y,g))));
  Theorem right=apply(fact(s,"boundary-color-value",pair(v,j->k),i,g),
    move_set(i,other,logic_eq_symmetry(list(s,"list-length-normalized",v,Y,g))));
  Symbol x=term(j->at,unary(norm,r),i);
  Theorem read=j->oldEntry?j->oldEntry(j->entries,x,sc_left(row)):function_list_entry(s,j->f,x,sc_left(row));
  Theorem same=chain(read,sc_under(sc_right(row),j->at,j->k,true));
  return chain(chain(left,fol_object_congruence(same,unary(j->clamp,B))),logic_eq_symmetry(right));
}
static Theorem tc_tail(TriangleChart*j){
  DefinitionState*s=j->s;Symbol g=j->guard,word=require_is_color_word(s);
  Symbol left=term(j->bc,j->r,j->f),right=term(j->bc,j->v,j->k);
  Theorem a=fact(s,"boundary-color-word",j->r,j->f,g),b=fact(s,"boundary-color-word",j->v,j->k,g);
  Theorem lengths=chain(chain(sc_right(a),sc_left(j->zip)),logic_eq_symmetry(sc_right(b)));
  return list_extensionality(s,left,right,sc_left(open_fact(sc_left(a),opened(word,left,left))),
    sc_left(open_fact(sc_left(b),opened(word,right,right))),lengths,tc_tail_at,j);
}
static Theorem tc_cons(TriangleChart*j,Symbol x,Symbol r,Symbol f){
  DefinitionState*s=j->s;Symbol g=j->guard,w=term(j->cons,x,r),map=require_list_map(s);
  Symbol body=tc_colour(j,ctx_lift(f),context.Bvar0);
  Theorem a=exact(g,opened(j->bc,w,f)),b=exact(g,opened(j->bc,r,f));
  Theorem pass=list(s,"list-map-cons",pair(x,r),body,g);
  pass=fol_align_conclusion(pass,eq_value(term(map,w,body),term(j->cons,tc_colour(j,f,x),term(map,r,body))));
  return chain(chain(a,pass),sc_under(logic_eq_symmetry(b),j->cons,tc_colour(j,f,x),true));
}
static Theorem tc_trace(TriangleChart*j,Symbol ring,Symbol diagram,Symbol f){
  DefinitionState*s=j->s;Symbol g=j->guard,trace=require_color_trace(s),norm=require_to_list(s),graph=require_function_graph(s);
  Symbol body=tc_colour(j,ctx_lift(f),term(j->at,ctx_lift(unary(norm,ring)),context.Bvar0));
  Symbol op=tc_colour(j,ctx_lift(f),context.Bvar0);
  Theorem actual=opened(require_diagram_trace(s),diagram,f);
  Theorem map=proof_trans(opened(j->bc,ring,f),opened(require_list_map(s),ring,op));
  map=proof_trans(map,fol_equal(get_thm(map)->f,term(graph,unary(j->len,ring),body)));
  Theorem size=exact(g,list_equation(s,"list-length-normalized",ring,Y));
  Theorem rename=chain(fol_object_congruence(size,term(graph,context.Bvar0,ctx_comp(body,ctx_keep(context.Tail)))),logic_eq_symmetry(exact(g,map)));
  return chain(exact(g,actual),fol_object_congruence(rename,unary(trace,context.Bvar0)));
}

/* The larger input to this lemma is a successful output of repair.
 * All boundary equations are for that very assignment. */
static Theorem tc_binary(Symbol op,Theorem left,Theorem right){
  Symbol a=view(get_thm(left)->y,equality_axioms.Eq).y,b=view(get_thm(right)->y,equality_axioms.Eq).x;
  return chain(sc_under(left,op,b,false),sc_under(right,op,a,true));
}

/* The whole suffix is read once from the same labelled graph.
 * Export the two new differences and the equality for the old trace. */
typedef struct {Symbol a,b,t;Theorem readX,readY,big,small;} TrianglePrefix;
static Theorem tc_read(TriangleChart*j,Symbol u,Theorem member){
  return j->oldEntry?j->oldEntry(j->entries,u,member):function_list_entry(j->s,j->f,u,member);
}
static TrianglePrefix tc_prefix(TriangleChart*j){
  DefinitionState*s=j->s;Symbol g=j->guard,B=context.Bvar0,tr=require_color_trace(s),
    path=require_color_path_trace(s),xo=j->xor,c=j->cons;
  Symbol Xc=tc_colour(j,j->k,j->hx),Yc=tc_colour(j,j->k,j->hy),Zc=tc_colour(j,j->k,j->z);
  Symbol r=term(j->bc,j->v,j->k),u=term(c,Yc,r),v=term(c,Zc,u);
  Symbol ys=term(c,j->hy,j->v),zs=term(c,j->z,ys);
  Theorem cy=tc_cons(j,j->hy,j->v,j->k);
  Theorem cz=chain(tc_cons(j,j->z,ys,j->k),sc_under(cy,c,Zc,true));
  Theorem large=chain(tc_cons(j,j->hx,zs,j->k),sc_under(cz,c,Xc,true));
  Theorem ends=sc_left(sc_right(sc_right(j->chart)));
  Theorem readX=fol_object_congruence(tc_read(j,j->x,sc_left(ends)),unary(j->clamp,B));
  Theorem readY=fol_object_congruence(tc_read(j,j->y,sc_right(ends)),unary(j->clamp,B));
  Theorem sy=chain(tc_cons(j,j->y,j->r,j->f),tc_binary(c,readY,tc_tail(j)));
  Theorem small=chain(tc_cons(j,j->x,term(c,j->y,j->r),j->f),tc_binary(c,readX,sy));
  Symbol word=require_is_color_word(s);
  Theorem wc=sc_left(fact(s,"boundary-color-word",j->S,j->k,g));
  Theorem wo=sc_left(fact(s,"boundary-color-word",j->R,j->f,g));
  Theorem full=rewrite(wc,fol_object_congruence(large,unary(word,B)));
  Theorem shortWord=rewrite(wo,fol_object_congruence(small,unary(word,B)));
  Theorem same=tc_trace(j,j->S,j->e,j->k);
  same=chain(chain(same,fol_object_congruence(large,unary(tr,B))),sc_cycle(s,Xc,v,full));
  Theorem zHead=list(s,"list-head-or-cons",pair(Zc,u),Xc,g),yHead=list(s,"list-head-or-cons",pair(Yc,r),Xc,g);
  Theorem start=sc_under(zHead,xo,Xc,true),next=sc_under(yHead,xo,Zc,true);
  Theorem end=chain(fact(s,"color-path-trace-cons",pair(Zc,u),Xc,g),sc_under(next,c,term(path,u,Xc),false));
  same=chain(same,tc_binary(c,start,end));
  Symbol i=term(xo,Xc,Zc),k=term(xo,Zc,Yc),t=term(path,u,Xc);
  Theorem sum=fact(s,"color-xor-associative",pair(Xc,Zc),k,g);
  Theorem fix=color_fixed(s,Yc,truth(g,four_color_member(s,term(j->at,j->k,j->hy))));
  Theorem cancellation=chain(fact(s,"color-xor-cancel",Zc,Yc,g),fix);
  sum=chain(sum,sc_under(cancellation,xo,Xc,true));
  Theorem newEdge=chain(sc_under(yHead,xo,Xc,true),logic_eq_symmetry(sum));
  Theorem before=chain(tc_trace(j,j->R,j->d,j->f),fol_object_congruence(small,unary(tr,B)));
  before=chain(before,sc_cycle(s,Xc,u,shortWord));
  before=chain(before,sc_under(newEdge,c,t,false));
  return (TrianglePrefix){i,k,t,readX,readY,same,before};
}
static Theorem tc_pinch(TriangleChart*j,Theorem hits,Theorem different,Theorem*apart){
  TrianglePrefix p=tc_prefix(j);
  DefinitionState*s=j->s;Symbol g=j->guard,B=context.Bvar0,xo=j->xor,c=j->cons;
  Symbol Zc=tc_colour(j,j->k,j->z),Yc=tc_colour(j,j->k,j->hy);
  Symbol i=p.a,k=p.b,t=p.t,first=term(c,j->b,j->t),last=term(c,k,t);
  Theorem same=chain(logic_eq_symmetry(hits),p.big);
  Theorem parts=rewrite(same,list(s,"list-cons-equality",pair(j->a,first),pair(i,last),g));
  Theorem second=chain(logic_eq_symmetry(list_identity(s,first,list(s,"list-cons-valid",j->b,j->t,g))),sc_right(parts));
  second=chain(second,list_identity(s,last,list(s,"list-cons-valid",k,t,g)));
  Theorem tails=rewrite(second,list(s,"list-cons-equality",pair(j->b,j->t),pair(k,t),g));
  Symbol eq=eq_value(term(j->at,j->k,j->hx),term(j->at,j->k,j->hy)),h=both(g,eq);
  Theorem endsSame=fol_object_congruence(sc_right(logic_assume(h)),unary(j->clamp,B));
  Theorem merge=chain(sc_under(endsSame,xo,Zc,false),fact(s,"color-xor-commutative",Yc,Zc,h));
  merge=chain(chain(logic_weaken(h,sc_left(parts)),merge),logic_eq_symmetry(logic_weaken(h,sc_left(tails))));
  *apart=reject(eq,contradict(merge,logic_weaken(h,different),boolean.False));
  Theorem sum=tc_binary(xo,sc_left(parts),sc_left(tails));
  Symbol d=term(xo,j->a,j->b);
  Theorem tail=chain(logic_eq_symmetry(list(s,"list-cons-normalized",d,t,g)),sc_under(logic_eq_symmetry(sc_right(tails)),c,d,true));
  tail=chain(tail,list(s,"list-cons-normalized",d,j->t,g));
  Theorem before=chain(p.small,sc_under(logic_eq_symmetry(sum),c,t,false));
  return chain(before,tail);
}

static Theorem tc_range(TriangleChart*j,Theorem fn,Theorem domain,Theorem image){
  DefinitionState*s=j->s;Symbol g=j->guard,k=j->k,four=require_four_colors(s);
  ThmBody def=view(j->f,require_function_graph(s));
  Theorem rule=truth(g,fun_graph_range_subset(s,j->D,def.y,four));
  Symbol all=view(get_thm(rule)->y,boolean.Impl).x,w=fol_witness(all,false);
  ThmBody condition=split_test(all,w);
  Symbol h=both(g,condition.x),v=term(j->at,j->h,w),value=term(j->at,k,v);
  Theorem maps=logic_weaken(h,sc_right(sc_left(j->chart)));
  Theorem inK=apply(fol_all_eliminate(maps,w),sc_right(logic_assume(h)));
  Theorem member=move_set(v,inK,logic_eq_symmetry(logic_weaken(h,domain)));
  Theorem hit=apply(truth(h,fun_apply_range(k,v)),sc_join(logic_weaken(h,fn),member));
  FolFold raw;fol_unfold_begin(&raw,j->at);
  hit=fol_align_conclusion(hit,set_in(value,fun_image(k)));
  fol_fold_end(&raw);
  Theorem typed=subset_member(value,fun_image(k),four,logic_weaken(h,image),hit);
  return apply(rule,fol_all_intro(all,logic_curry(fol_align_conclusion(typed,condition.y))));
}

static Theorem tc_chord(TriangleChart*j,Theorem apart,Symbol g,bool reverse){
  Symbol h=j->h,k=j->k,at=j->at;
  Theorem pairEq=sc_right(logic_assume(g));
  Theorem l=sc_under(sc_under(sc_left(pairEq),at,h,true),at,k,true);
  Theorem r=sc_under(sc_under(sc_right(pairEq),at,h,true),at,k,true);
  Symbol p=view(get_thm(l)->y,equality_axioms.Eq).x,q=view(get_thm(r)->y,equality_axioms.Eq).x;
  Symbol eq=eq_value(p,q),a=both(g,eq);
  Theorem joined=chain(chain(logic_eq_symmetry(logic_weaken(a,l)),sc_right(logic_assume(a))),logic_weaken(a,r));
  if(reverse)joined=logic_eq_symmetry(joined);
  return reject(eq,contradict(joined,logic_weaken(a,apart),boolean.False));
}

static Theorem tc_edges(TriangleChart*j,Theorem apart,Theorem proper,Symbol all){
  DefinitionState*s=j->s;Symbol g=j->guard,w=fol_witness(all,false),u=p0(w),v=p1(w);
  ThmBody condition=split_test(all,w);
  Symbol h=both(g,condition.x),i=term(j->at,j->h,u),l=term(j->at,j->h,v);
  Theorem cover=logic_weaken(h,sc_left(sc_right(j->chart)));
  Theorem row=apply(fol_all_eliminate(cover,w),sc_right(logic_assume(h)));
  Theorem split=sc_right(row);
  ThmBody alternatives=view(get_thm(split)->y,boolean.Or);
  Symbol keep=both(h,alternatives.x),restore=both(h,alternatives.y);
  Theorem onEdge=apply(fol_all_eliminate(logic_weaken(keep,proper),pair(i,l)),sc_right(logic_assume(keep)));
  ThmBody sides=view(alternatives.y,boolean.Or);
  Theorem forward=tc_chord(j,apart,both(restore,sides.x),false);
  Theorem backward=tc_chord(j,apart,both(restore,sides.y),true);
  Theorem onChord=logic_or_cases(sc_right(logic_assume(restore)),forward,backward);
  Theorem neq=logic_or_cases(split,fol_align_conclusion(onEdge,get_thm(onChord)->y),onChord);
  Theorem left=function_list_entry(s,j->f,u,sc_left(sc_left(row)));
  Theorem right=function_list_entry(s,j->f,v,sc_right(sc_left(row)));
  Theorem xy=tc_binary(equality_axioms.Eq,left,right);
  Theorem move=fol_object_congruence(logic_eq_symmetry(xy),neg(context.Bvar0));
  return fol_all_intro(all,logic_curry(fol_align_conclusion(rewrite(neq,move),condition.y)));
}

static Theorem tc_proper(TriangleChart*j,Theorem apart){
  DefinitionState*s=j->s;Symbol g=j->guard,op=require_four_coloring(s),k=j->k;
  Theorem def=opened(op,j->H,j->f);
  ThmBody shape=view(get_thm(def)->f,boolean.And),a=view(shape.y,boolean.And),b=view(a.y,boolean.And),c=view(b.y,boolean.And);
  Theorem old=open_fact(j->colour,opened(op,j->K,k)),data=sc_right(old);
  Theorem proper=sc_right(sc_right(sc_right(data)));
  Theorem edges=tc_edges(j,apart,proper,c.y);
  Theorem fn=fol_align_conclusion(sc_left(data),fun_function(k));
  Theorem domain=fol_align_conclusion(sc_left(sc_right(data)),eq_value(fun_domain(k),p0(j->K)));
  FolFold raw;fol_unfold_begin(&raw,require_function_image(s));
  Theorem image=fol_align_conclusion(sc_left(sc_right(sc_right(data))),set_subset(fun_image(k),require_four_colors(s)));
  Theorem range=fol_align_conclusion(tc_range(j,fn,domain,image),c.x);
  fol_fold_end(&raw);
  ThmBody graph=view(j->f,require_function_graph(s));
  Theorem total=truth(g,fun_graph_function(s,graph.x,graph.y));
  Theorem dom=truth(g,fun_graph_domain(s,graph.x,graph.y));
  Theorem laws=sc_join(sc_left(sc_left(j->chart)),sc_join(total,sc_join(dom,sc_join(range,edges))));
  return fol_rewrite_reverse(fol_align_conclusion(laws,get_thm(def)->f),def);
}
static Theorem tc_restrict(TriangleChart*j,Theorem input){
  DefinitionState*s=j->s;Symbol g=j->guard,t=term(j->cons,j->a,term(j->cons,j->b,j->t));
  Symbol old=term(j->cons,term(j->xor,j->a,j->b),j->t);
  Theorem source=sc_right(input),ext=sc_right(source);
  Theorem some=sc_right(open_fact(ext,opened(require_diagram_extension_at_trace(s),j->e,t)));
  j->k=fol_witness(get_thm(some)->y,true);
  Theorem witness=fol_exists_eliminate(some);
  j->colour=sc_left(witness);
  Symbol body=term(j->at,ctx_lift(j->k),term(j->at,ctx_lift(j->h),context.Bvar0));
  j->f=term(require_function_graph(s),j->D,body);
  Theorem apart;
  Theorem trace=tc_pinch(j,sc_right(witness),sc_right(sc_right(sc_right(sc_left(source)))),&apart);
  Theorem proper=tc_proper(j,apart);
  Symbol w=term(j->bc,j->R,j->f);
  Theorem shape=fact(s,"boundary-color-word",j->R,j->f,g);
  TraceWord word=trace_word(s,w,sc_left(shape));
  Theorem length=trace_length(&word,fact(s,"color-trace-list",w,Y,g));
  Theorem written=chain(logic_eq_symmetry(trace),tc_trace(j,j->R,j->d,j->f));
  Theorem l=chain(fol_object_congruence(written,unary(j->len,context.Bvar0)),chain(length,sc_right(shape)));
  Theorem valid=move_set(old,sc_right(sc_left(sc_left(source))),fol_object_congruence(l,unary(require_trace_space(s),context.Bvar0)));
  return apply(fact(s,"diagram-extension-witness",j->d,pair(j->f,old),g),sc_join(valid,sc_join(proper,trace)));
}

static Theorem tc_length(TriangleChart*j){
  DefinitionState*s=j->s;Symbol g=j->guard,c=j->cons,ns=require_natural_successor(s);
  Symbol yr=term(c,j->y,j->r),yv=term(c,j->hy,j->v),zv=term(c,j->z,yv),B=context.Bvar0;
  Theorem a=list(s,"list-cons-length",j->y,j->r,g);
  Theorem b=list(s,"list-cons-length",j->hy,j->v,g);
  Theorem first=chain(chain(a,fol_object_congruence(sc_left(j->zip),unary(ns,B))),logic_eq_symmetry(b));
  Theorem second=chain(list(s,"list-cons-length",j->z,yv,g),
    fol_object_congruence(logic_eq_symmetry(first),unary(ns,B)));
  Theorem same=chain(second,logic_eq_symmetry(list(s,"list-cons-length",j->x,yr,g)));
  Theorem len=chain(list(s,"list-cons-length",j->hx,zv,g),fol_object_congruence(same,unary(ns,B)));
  return len;
}
static Theorem tc_repair(TriangleChart*j,Theorem input){
  DefinitionState*s=j->s;Symbol g=j->guard;
  Theorem len=tc_length(j);
  Theorem rule=fact(s,"diagram-split-projection",pair(j->d,j->e),Y,g);
  Symbol core=view(get_thm(rule)->y,boolean.Impl).x,all=view(view(core,boolean.And).y,boolean.And).x;
  Symbol w=fol_witness(all,false),h=both(g,split_test(all,w).x);
  Theorem step=apply(fact(s,"diagram-triangle-restriction",X,w,h),
    sc_join(logic_weaken(h,j->chart),sc_right(logic_assume(h))));
  Theorem proj=fol_all_intro(all,logic_curry(step));
  Theorem premise=sc_right(input),letters=sc_left(premise);
  Theorem old=sc_join(sc_left(letters),sc_join(sc_right(letters),sc_right(premise)));
  return apply(rule,sc_join(len,sc_join(proj,old)));
}
static Theorem chart_argument(DefinitionState*s,Theorem input,bool repair){
  FolOperator extra[]={{require_color_path_trace(s),0,2},{require_list_head_or(s),0,2},{require_list_map(s),2,2},
    {require_diagram_trace(s),0,2},{require_diagram_extension_at_trace(s),0,2},{require_diagram_good_at_trace(s),0,2},
    {require_four_coloring(s),0,2},{require_simple_graph(s),0,1},{require_four_colors(s),0,0},
    {require_nonzero_colors(s),0,0}};
  FolFold f[sizeof(extra)/sizeof(*extra)];fol_operators_begin(f,sizeof(extra)/sizeof(*extra),extra);
  TriangleChart j=chart_data(s,input);
  Theorem out=repair?tc_repair(&j,input):tc_restrict(&j,input);
  fol_operators_end(f,sizeof(extra)/sizeof(*extra));return out;
}
