/* Move the origin around the entire cycle, including the closing edge.
 * Palette actions are pointwise. Switches use the rotated matching. */
static void turn_prepare(DefinitionState*s,unsigned kind){
  const char *laws[]={"trace-space-shape","ring-rotate-shape","ring-rotate-range",
    "trace-source-word","ring-rotate-trace","color-trace-space"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);i++)(void)four_color_finitary_fact(s,laws[i],X,Y);
  (void)list_truth(s,"to-list-identity",X,Y);(void)list_truth(s,"list-length-natural",X,Y);
  (void)arithmetic(s,"to-nat-identity",X,Y,boolean.True);
  if(kind==5){
    (void)four_color_finitary_fact(s,"diagram-turn-contract",X,Y);
    (void)list_truth(s,"list-rotate-by-zero",X,Y);(void)list_truth(s,"list-rotate-by-step",X,Y);
    (void)set(s,"nat-weak-induction",X,Y,boolean.True);
    return;
  }
  if(kind>=3){
    const char *core[]={"trace-turn-type","boundary-color-word","boundary-colors-rotate",
      "color-trace-list","ring-rotate-back-inverses","diagram-extension-witness","trace-turn-closed"};
    for(unsigned i=0;i<sizeof(core)/sizeof(*core);i++)(void)four_color_finitary_fact(s,core[i],X,Y);
    (void)set_image_membership(X,Y,context.Bvar0);(void)set_subset_eliminate(X,Y,X);
    (void)list_truth(s,"list-length-normalized",X,Y);
    if(kind==4)(void)four_color_finitary_fact(s,"diagram-turn-good",X,Y);
  }
  if(kind==2){
    (void)four_color_finitary_fact(s,"trace-turn-type",X,Y);
    (void)four_color_finitary_fact(s,"trace-turn-palette",X,Y);
    (void)four_color_finitary_fact(s,"trace-switch-rotate",X,Y);
    (void)set_image_membership(X,Y,context.Bvar0);(void)set_subset_eliminate(X,Y,X);
    (void)arithmetic(s,"to-nat-idempotent",X,Y,boolean.True);
  }
  if(kind==1){
    (void)four_color_finitary_fact(s,"trace-turn-type",X,Y);
    (void)four_color_finitary_fact(s,"trace-palette-rows",X,Y);
    (void)four_color_finitary_fact(s,"ring-rotate-at",X,Y);
    (void)list_truth(s,"list-cyclic-index",X,Y);
    (void)list_truth(s,"list-length-valid",X,Y);
  }
}
static Theorem turn_subset(DefinitionState*s,Symbol t,Symbol set,Theorem typed,Theorem src){
  Symbol g=get_thm(typed)->x,B=context.Bvar0,r=unary(require_list_rotate_once(s),t),range=require_function_image(s);
  Theorem old=list_identity(s,t,typed),fresh=list_identity(s,r,sc_left(fact(s,"ring-rotate-shape",t,Y,g)));
  Theorem same=chain(logic_eq_symmetry(fol_object_congruence(fresh,unary(range,B))),fact(s,"ring-rotate-range",t,Y,g));
  same=chain(same,fol_object_congruence(old,unary(range,B)));
  return rewrite(src,fol_object_congruence(logic_eq_symmetry(same),set_subset(B,ctx_lift(set))));
}
static Theorem turn_type(DefinitionState*s,Theorem input){
  Symbol g=get_thm(input)->x,rot=require_list_rotate_once(s),len=require_list_length(s),n=unary(len,X);
  Symbol B=context.Bvar0,word=require_is_color_word(s),space=require_trace_space(s),image=require_function_image(s);
  Theorem shape=apply(fact(s,"trace-space-shape",Y,n,g),input);
  Theorem source=apply(fact(s,"trace-source-word",Y,n,g),input);
  Symbol w=fol_witness(get_thm(source)->y,true),v=unary(rot,w);
  Theorem info=fol_exists_eliminate(source),valid=sc_left(info),dims=sc_right(info);
  Theorem data=open_fact(valid,opened(word,w,w)),size=fact(s,"ring-rotate-shape",w,Y,g);
  Theorem colors=turn_subset(s,w,require_four_colors(s),sc_left(data),sc_right(data));
  Theorem newWord=fol_rewrite_reverse(sc_join(sc_left(size),colors),opened(word,v,v));
  Theorem same=chain(apply(fact(s,"ring-rotate-trace",w,Y,g),valid),
    fol_object_congruence(logic_eq_symmetry(sc_left(dims)),unary(rot,B)));
  Symbol nz=require_nonzero_colors(s);
  Theorem support=turn_subset(s,Y,nz,sc_left(shape),sc_left(sc_right(sc_right(shape))));
  Theorem proper=rewrite(support,fol_object_congruence(logic_eq_symmetry(same),set_subset(unary(image,B),ctx_lift(nz))));
  Theorem fit=apply(fact(s,"color-trace-space",v,Y,g),sc_join(newWord,proper));
  Theorem turned=move_point(unary(space,unary(len,v)),fit,same);
  Theorem natural=apply(arithmetic(s,"to-nat-identity",n,Y,g),list(s,"list-length-natural",X,Y,g));
  Theorem bound=chain(chain(sc_right(size),sc_right(dims)),chain(sc_left(sc_right(shape)),natural));
  Theorem target=chain(bound,logic_eq_symmetry(sc_right(fact(s,"ring-rotate-shape",X,Y,g))));
  return move_set(unary(rot,Y),turned,fol_object_congruence(target,unary(space,B)));
}

typedef struct {
  DefinitionState*s;Symbol left,renamed,t,p;Theorem leftRows,rightRows,oldList;
} TurnPalette;
static Theorem turn_index(Symbol i,Symbol g,void*data){
  TurnPalette*v=data;DefinitionState*s=v->s;
  Symbol len=require_list_length(s),at=require_graph_apply(s),j=next_index(s,unary(len,v->t),i),B=context.Bvar0;
  Theorem entry=logic_extract(g,set_in(i,unary(len,v->left)));
  Theorem l=logic_weaken(g,sc_right(v->leftRows)),r=logic_weaken(g,sc_right(v->rightRows));
  Theorem rot=move_set(i,entry,sc_left(l));
  Theorem bound=move_set(i,rot,sc_right(fact(s,"ring-rotate-shape",v->t,Y,g)));
  Theorem next=apply(list(s,"list-cyclic-index",v->t,i,g),bound);
  Theorem left=apply(fol_all_eliminate(sc_right(l),i),rot);
  Theorem step=apply(fact(s,"ring-rotate-at",v->t,i,g),bound);
  step=chain(step,normal_at(s,v->t,j,logic_weaken(g,v->oldList)));
  Symbol p=ctx_lift(v->p),body=term(require_four_color_xor(s),term(at,p,boolean.False),term(at,p,B));
  left=chain(left,fol_object_congruence(step,body));
  left=chain(left,logic_eq_symmetry(apply(fol_all_eliminate(sc_right(r),j),next)));
  Theorem right=apply(fact(s,"ring-rotate-at",v->renamed,i,g),move_set(i,bound,logic_eq_symmetry(sc_left(r))));
  Symbol k=next_index(s,unary(len,v->renamed),i);
  right=chain(right,normal_at(s,v->renamed,k,logic_weaken(g,sc_left(v->rightRows))));
  Theorem pos=fol_object_congruence(sc_left(r),next_index(s,B,ctx_lift(i)));
  right=chain(right,sc_under(pos,at,v->renamed,true));
  return chain(left,logic_eq_symmetry(right));
}
static Theorem turn_palette(DefinitionState*s,Theorem input){
  Symbol g=get_thm(input)->x,rot=require_list_rotate_once(s),pal=require_trace_palette(s);
  Symbol r=unary(rot,X),u=term(pal,X,Y),a=term(pal,r,Y),b=unary(rot,u);
  Theorem initial=apply(fact(s,"trace-space-shape",X,unary(require_list_length(s),X),g),sc_left(input));
  Theorem typed=apply(fact(s,"trace-turn-type",X,X,g),sc_left(input));
  Theorem left=apply(fact(s,"trace-palette-rows",pair(r,Y),Y,g),sc_join(typed,sc_right(input)));
  Theorem right=apply(fact(s,"trace-palette-rows",pair(X,Y),Y,g),input);
  Theorem shape=fact(s,"ring-rotate-shape",u,Y,g);
  Theorem l=chain(sc_left(sc_right(left)),sc_right(fact(s,"ring-rotate-shape",X,Y,g)));
  Theorem back=chain(sc_right(shape),sc_left(sc_right(right)));
  TurnPalette info={s,a,u,X,Y,left,right,sc_left(initial)};
  return list_extensionality(s,a,b,sc_left(left),sc_left(shape),chain(l,logic_eq_symmetry(back)),turn_index,&info);
}
static Theorem turn_unpack(DefinitionState*s,Symbol src,Symbol word,Theorem member){
  Theorem read=set_image_membership(word,src,unary(require_list_rotate_once(s),context.Bvar0));
  return fol_exists_eliminate(open_fact(member,read));
}
typedef struct {
  DefinitionState*s;Symbol from,to,r,space;Theorem inside;
} TurnFamily;
static Theorem turn_member(TurnFamily*v,Theorem in,Symbol t){
  return subset_member(t,v->from,v->space,logic_weaken(get_thm(in)->x,v->inside),in);
}
static Theorem turn_preserves(TurnFamily*v,Symbol g,Symbol all,Theorem law,bool palettes){
  DefinitionState*s=v->s;Symbol w=fol_witness(all,false),r=v->r,n=unary(require_list_length(s),r);
  ThmBody clause=split_test(all,w);
  Symbol h=both(g,clause.x),t=p0(w),d=p1(w);
  Theorem item=sc_right(logic_assume(h)),pre=turn_unpack(s,v->from,t,sc_left(item));
  Theorem member=sc_left(pre),same=sc_right(pre),condition=sc_right(item);
  Symbol u=view(get_thm(member)->y,sets.In).x;
  Theorem initial=turn_member(v,member,u),typed=four_color_trace_space_self(s,u,n,initial);
  Theorem earlier=apply(fol_all_eliminate(logic_weaken(h,law),pair(u,d)),sc_join(member,condition));
  Theorem image=truth(h,eq_reflexive(v->to)),result;
  if(palettes){
    Symbol pal=require_trace_palette(s);
    Theorem moved=rotate_image_member(s,term(pal,u,d),earlier,image);
    Theorem action=apply(fact(s,"trace-turn-palette",u,d,h),sc_join(typed,condition));
    Theorem pos=chain(sc_under(same,pal,d,false),action);
    result=move_point(v->to,moved,logic_eq_symmetry(pos));
  }else{
    Symbol sw=require_trace_switch_witness(s),rot=require_list_rotate_once(s);
    Theorem def=opened(sw,v->from,pair(u,d));
    Theorem prior=fol_rewrite_reverse(fol_align_conclusion(earlier,get_thm(def)->f),def);
    Theorem turned=apply(fact(s,"trace-turn-type",r,u,h),initial);
    Theorem self=four_color_trace_space_self(s,unary(rot,u),unary(require_list_length(s),unary(rot,r)),turned);
    Theorem guard=sc_join(sc_join(typed,sc_join(self,condition)),sc_join(image,sc_join(member,prior)));
    Theorem current=apply(fact(s,"trace-switch-rotate",pair(v->from,v->to),pair(u,d),h),guard);
    Symbol body=term(sw,ctx_lift(v->to),pair(context.Bvar0,ctx_lift(d)));
    Theorem at=rewrite(sc_right(current),fol_object_congruence(logic_eq_symmetry(same),body));
    result=open_fact(at,opened(sw,v->to,pair(t,d)));
  }
  return fol_all_intro(all,logic_curry(fol_align_conclusion(result,clause.y)));
}
static Theorem turn_closed(DefinitionState*s,Theorem input,Symbol goal){
  Symbol g=get_thm(input)->x,closed=require_kempe_closed(s),space=require_trace_space(s),len=require_list_length(s);
  ThmBody dest=view(goal,closed);
  Theorem before=open_fact(input,opened(closed,unary(len,X),Y));
  TurnFamily v={s,Y,dest.y,X,unary(space,unary(len,X)),sc_left(before)};
  Symbol domain=unary(space,dest.x),w=set_subset_witness(dest.y,domain),h=both(g,set_in(w,dest.y));
  Theorem pre=turn_unpack(s,Y,w,sc_right(logic_assume(h)));
  Symbol t=view(get_thm(sc_left(pre))->y,sets.In).x;
  Theorem typed=apply(fact(s,"trace-turn-type",X,t,h),turn_member(&v,sc_left(pre),t));
  Theorem now=move_point(domain,typed,logic_eq_symmetry(sc_right(pre)));
  Theorem subset=set_subset_intro(dest.y,domain,logic_curry(now));
  Theorem def=opened(closed,dest.x,dest.y);
  ThmBody rest=view(view(get_thm(def)->f,boolean.And).y,boolean.And);
  Theorem palettes=turn_preserves(&v,g,rest.x,sc_left(sc_right(before)),true);
  Theorem switches=turn_preserves(&v,g,rest.y,sc_right(sc_right(before)),false);
  return fol_rewrite_reverse(sc_join(subset,sc_join(palettes,switches)),def);
}
typedef struct {
  DefinitionState*s;Symbol d,r,e,rot,trace,len;
} TurnDisk;
static TurnDisk turn_disk(DefinitionState*s){
  Symbol rot=require_list_rotate_once(s);
  return (TurnDisk){s,X,p1(X),pair(p0(X),unary(rot,p1(X))),rot,require_diagram_trace(s),require_list_length(s)};
}
static Theorem turn_trace(const TurnDisk*v,Symbol g,Symbol k,Theorem*isList){
  DefinitionState*s=v->s;Symbol B=context.Bvar0,r=v->r,tr=require_color_trace(s);
  TriangleChart chart={.s=s,.guard=g,.at=require_graph_apply(s),.len=v->len,
    .bc=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),.clamp=require_to_four_color(s)};
  Symbol w=term(chart.bc,r,k);
  Theorem word=sc_left(fact(s,"boundary-color-word",r,k,g));
  Theorem before=tc_trace(&chart,r,v->d,k);
  Theorem after=tc_trace(&chart,unary(v->rot,r),v->e,k);
  Theorem action=apply(fact(s,"ring-rotate-trace",w,Y,g),word);
  Theorem step=fol_object_congruence(fact(s,"boundary-colors-rotate",r,k,g),unary(tr,B));
  if(isList)*isList=rewrite(fact(s,"color-trace-list",w,Y,g),
    fol_object_congruence(logic_eq_symmetry(before),unary(require_is_list(s),B)));
  return chain(chain(after,step),chain(action,fol_object_congruence(logic_eq_symmetry(before),unary(v->rot,B))));
}
static Theorem turn_return(const TurnDisk*v,Symbol t,Theorem member,Theorem equal,Theorem ext){
  DefinitionState*s=v->s;Symbol h=get_thm(member)->x,op=require_diagram_extension_at_trace(s);
  Theorem some=sc_right(open_fact(ext,opened(op,v->e,t)));
  Symbol k=fol_witness(get_thm(some)->y,true),a=term(v->trace,v->d,k);
  Theorem pairHit=fol_exists_eliminate(some),listA;
  Theorem moved=turn_trace(v,h,k,&listA);
  Symbol u=view(get_thm(member)->y,sets.In).x;
  Theorem together=chain(logic_eq_symmetry(moved),chain(sc_right(pairHit),equal));
  Theorem shape=apply(fact(s,"trace-space-shape",u,unary(v->len,v->r),h),member);
  Theorem left=sc_right(apply(fact(s,"ring-rotate-back-inverses",a,Y,h),listA));
  Theorem right=sc_right(apply(fact(s,"ring-rotate-back-inverses",u,Y,h),sc_left(shape)));
  Theorem old=fol_object_congruence(together,unary(require_ring_rotate_back(s),context.Bvar0));
  Theorem same=chain(chain(logic_eq_symmetry(left),old),right);
  return apply(fact(s,"diagram-extension-witness",v->d,pair(k,u),h),
    sc_join(member,sc_join(sc_left(pairHit),same)));
}
static Theorem turn_good(DefinitionState*s,Theorem input){
  TurnDisk v=turn_disk(s);
  Symbol g=get_thm(input)->x,good=require_diagram_good_at_trace(s),closed=require_kempe_closed(s);
  Theorem def=opened(good,v.d,Y);
  Symbol all=view(get_thm(def)->f,boolean.And).y,P=fol_witness(all,false);
  ThmBody clause=split_test(all,P);Symbol h=both(g,clause.x),Q=term(sets.Image,P,unary(v.rot,context.Bvar0));
  Theorem before=sc_right(logic_assume(h));
  Theorem closure=apply(fact(s,"trace-turn-closed",v.r,P,h),sc_left(before));
  Theorem hit=rotate_image_member(s,Y,sc_right(before),truth(h,eq_reflexive(Q)));
  Theorem upper=open_fact(logic_weaken(h,sc_right(input)),opened(good,v.e,unary(v.rot,Y)));
  Theorem some=apply(fol_all_eliminate(sc_right(upper),Q),sc_join(closure,hit));
  Symbol t=fol_witness(get_thm(some)->y,true);
  Theorem result=fol_exists_eliminate(some),prior=turn_unpack(s,P,t,sc_left(result));
  Symbol u=view(get_thm(sc_left(prior))->y,sets.In).x,n=unary(v.len,v.r);
  Theorem source=open_fact(sc_left(before),opened(closed,n,P));
  Theorem member=subset_member(u,P,unary(require_trace_space(s),n),sc_left(source),sc_left(prior));
  Theorem ext=turn_return(&v,t,member,sc_right(prior),sc_right(result));
  Theorem one=fol_exists_intro(clause.y,u,sc_join(sc_left(prior),ext));
  return fol_rewrite_reverse(sc_join(sc_left(input),fol_all_intro(all,logic_curry(one))),def);
}
static Theorem turn_contract(DefinitionState*s,Theorem input,Symbol goal){
  TurnDisk v=turn_disk(s);
  Symbol g=get_thm(input)->x,k=fol_witness(goal,false),t=term(v.trace,v.d,k);
  ThmBody clause=split_test(goal,k);
  Symbol h=both(g,clause.x),good=require_diagram_good_at_trace(s);
  Theorem ready=sc_right(logic_assume(h)),before=sc_right(ready);
  Theorem rotated=apply(fact(s,"trace-turn-type",v.r,t,h),before);
  Theorem same=turn_trace(&v,h,k,NULL);
  Symbol space=unary(require_trace_space(s),unary(v.len,unary(v.rot,v.r)));
  Theorem valid=move_point(space,rotated,logic_eq_symmetry(same));
  Theorem from=apply(fol_all_eliminate(logic_weaken(h,input),k),sc_join(sc_left(ready),valid));
  Theorem turned=rewrite(from,sc_under(same,good,v.e,true));
  Theorem original=apply(fact(s,"diagram-turn-good",v.d,t,h),sc_join(before,turned));
  return fol_all_intro(goal,logic_curry(fol_align_conclusion(original,clause.y)));
}
/* Positive repair is a predicate of an ordered ring. Iterating this
 * predicate change never recomputes a transport of matchings. */
static Symbol turn_positive(DefinitionState*s,Symbol graph,Symbol ring,Symbol marks){
  Symbol d=ctx_lift(pair(graph,ring)),w=context.Bvar0;
  Symbol t=term(require_diagram_trace(s),d,w),space=unary(require_trace_space(s),unary(require_list_length(s),ring));
  Symbol proper=term(require_graph_contract_coloring(s),ctx_lift(pair(graph,marks)),w);
  return quant_all_implies(both(proper,set_in(t,ctx_lift(space))),term(require_diagram_good_at_trace(s),d,t));
}
static Theorem turn_transport(DefinitionState*s,Symbol graph,Symbol marks,Theorem law,Theorem eq){
  Symbol b=context.Bvar0;
  return rewrite(law,fol_object_congruence(eq,turn_positive(s,ctx_lift(graph),b,ctx_lift(marks))));
}
static _Thread_local DefinitionState*turn_scope;
static Theorem turn_step(Symbol i,Theorem natural,Theorem induction){
  DefinitionState*s=turn_scope;
  Symbol H=p0(X),m=p0(Y),r=p1(X),go=require_list_rotate_by(s),u=term(go,r,i);
  Symbol next=term(go,r,unary(require_successor(s),i)),h=both(get_thm(natural)->x,turn_positive(s,H,next,m));
  Theorem step=apply(list(s,"list-rotate-by-step",r,i,h),logic_weaken(h,natural));
  Theorem turned=turn_transport(s,H,m,sc_right(logic_assume(h)),step);
  Theorem at=apply(fact(s,"diagram-turn-contract",pair(H,u),m,h),turned);
  return logic_curry(apply(logic_weaken(h,induction),at));
}
static Theorem turn_many(DefinitionState*s,Theorem input){
  Symbol g=get_thm(input)->x,r=p1(X),H=p0(X),m=p0(Y),go=require_list_rotate_by(s);
  Symbol base=term(go,r,boolean.False),given=turn_positive(s,H,base,m);
  Theorem zero=exact(given,list_equation(s,"list-rotate-by-zero",r,Y));
  Theorem first=turn_transport(s,H,m,logic_assume(given),zero);
  Symbol body=turn_positive(s,ctx_lift(H),term(go,ctx_lift(r),context.Bvar0),ctx_lift(m));
  Symbol pred=term(boolean.Impl,body,ctx_lift(turn_positive(s,H,r,m)));
  DefinitionState*old=turn_scope;turn_scope=s;
  Theorem all=arithmetic_natural_induction(s,pred,first,turn_step,require_to_nat(s));
  turn_scope=old;
  Theorem law=apply(fol_all_eliminate(truth(g,all),p1(Y)),sc_left(input));
  return apply(law,sc_right(input));
}
static Theorem turn_proof(DefinitionState*s,Theorem input,Symbol goal,unsigned kind){
  FolOperator extra[]={{require_four_colors(s),0,0},{require_nonzero_colors(s),0,0},
    {require_diagram_trace(s),0,2},{require_graph_contract_coloring(s),0,2},
    {require_diagram_good_at_trace(s),0,2},{require_diagram_extension_at_trace(s),0,2},
    {require_four_coloring(s),0,2},{require_list_map(s),2,2},
    {require_list_rotate_by(s),0,2},{require_kempe_closed(s),0,2},{require_trace_switch_witness(s),0,2},
    {require_noncrossing_matching(s),0,2},{require_matching_selection(s),0,2}};
  FolFold f[sizeof(extra)/sizeof(*extra)];fol_operators_begin(f,sizeof(extra)/sizeof(*extra),extra);
  Theorem out=kind==0?turn_type(s,input):kind==1?turn_palette(s,input):
    kind==2?turn_closed(s,input,goal):kind==3?turn_good(s,input):kind==4?turn_contract(s,input,goal):turn_many(s,input);
  fol_operators_end(f,sizeof(extra)/sizeof(*extra));return out;
}
