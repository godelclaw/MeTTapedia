/* Prefix replacement for a realised cyclic word. The old vertices
 * start with x and the new ones with x, x XOR a. The remaining
 * path, including its endpoint x, is literally the same term. */
static void split_prepare(DefinitionState*s){
  const char *laws[]={"trace-source-word","trace-space-shape","color-path-trace-cyclic",
    "color-path-trace-cons","color-path-trace-shape","color-xor-commutative",
    "color-xor-cancel","color-xor-associative","color-word-cons","color-trace-support-cons",
    "color-trace-space","to-color-identity","color-member"};
  const char *lists[]={"list-cons-valid","list-nonempty-decomposition","list-head-or-cons",
    "list-cons-normalized","list-cons-equality","list-cons-length","to-list-identity","to-list-valid"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);i++)(void)four_color_finitary_fact(s,laws[i],X,Y);
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);i++)(void)list_truth(s,lists[i],X,Y);
  (void)list_cons_image(s,X,Y);(void)set_union_inclusion(X,Y,true);(void)set_union_inclusion(X,Y,false);
  (void)set_subset_transitive(X,Y,X);(void)four_color_zero_successor_member(s,X);
  (void)four_color_xor_clamp(s);(void)four_color_member(s,X);
  (void)arithmetic(s,"to-nat-idempotent",X,Y,boolean.True);
}

static Theorem sc_join(Theorem a,Theorem b){return bool_implications_conjoin(a,b);}
static Theorem sc_left(Theorem a){return logic_and_left(a);}
static Theorem sc_right(Theorem a){return logic_and_right(a);}
static Theorem sc_under(Theorem eq,Symbol op,Symbol fixed,bool right){
  return fol_object_congruence(eq,right?term(op,ctx_lift(fixed),context.Bvar0):
                                     term(op,context.Bvar0,ctx_lift(fixed)));
}
static Theorem sc_word_cons(DefinitionState*s,Symbol x,Symbol v,Theorem typed,Theorem tail){
  Theorem pref=apply(fact(s,"color-word-cons",x,v,get_thm(tail)->x),tail);
  Theorem eq=sc_under(color_fixed(s,x,typed),require_list_cons(s),v,false);
  return rewrite(pref,fol_object_congruence(eq,unary(require_is_color_word(s),context.Bvar0)));
}

/* Read the cyclic trace of a cons as one edge and a path with
 * prescribed endpoint. In particular a one-vertex word has edge 0. */
static Theorem sc_cycle(DefinitionState*s,Symbol x,Symbol v,Theorem word){
  Symbol g=get_thm(word)->x,w=term(require_list_cons(s),x,v),path=require_color_path_trace(s);
  Theorem cyc=apply(fact(s,"color-path-trace-cyclic",w,Y,g),word);
  Theorem head=list(s,"list-head-or-cons",pair(x,v),boolean.False,g);
  return chain(logic_eq_symmetry(cyc),chain(sc_under(head,path,w,true),
    fact(s,"color-path-trace-cons",pair(x,v),x,g)));
}

static Theorem sc_size_inner(DefinitionState*s,Theorem input){
  Symbol g=get_thm(input)->x,Z=boolean.False,B=context.Bvar0,cons=require_list_cons(s),
    norm=require_to_list(s),image=require_function_image(s),word=require_is_color_word(s),
    len=require_list_length(s),xor=require_four_color_xor(s),path=require_color_path_trace(s),
    trace=require_color_trace(s),space=require_trace_space(s),four=require_four_colors(s),
    nz=require_nonzero_colors(s),ns=require_natural_successor(s);
  Symbol a=p0(p0(X)),b=p1(p0(X)),u=p1(X),c=term(xor,a,b),old=term(cons,c,u),
    inner=term(cons,b,u),out=term(cons,a,inner);
  Theorem letters=sc_left(input),initial=sc_right(input);
  Theorem info=apply(fact(s,"trace-space-shape",old,Y,g),initial);
  Theorem realization=apply(fact(s,"trace-source-word",old,Y,g),initial);
  Symbol w=fol_witness(get_thm(realization)->y,true);
  Theorem data=fol_exists_eliminate(realization),cw=sc_left(data),dims=sc_right(data);
  Theorem props=open_fact(cw,opened(word,w,w)),fixed=list_identity(s,w,sc_left(props));
  Theorem atZero=move_set(Z,cons_zero_index(s,c,u,g),logic_eq_symmetry(sc_right(dims)));
  Symbol empty=eq_value(unary(len,w),Z),h=both(g,empty);
  Theorem no=reject(empty,fol_rewrite(move_set(Z,logic_weaken(h,atZero),sc_right(logic_assume(h))),set_empty(Z)));
  Theorem decomp=apply(list(s,"list-nonempty-decomposition",w,Y,g),no);
  Symbol x=term(require_graph_apply(s),unary(norm,w),Z),t=unary(require_list_tail(s),w),v=unary(norm,t);
  Symbol z=term(xor,x,a),second=term(cons,z,v),newWord=term(cons,x,second);
  Theorem asCons=chain(logic_eq_symmetry(fixed),sc_right(decomp));
  Theorem split=chain(asCons,logic_eq_symmetry(list(s,"list-cons-normalized",x,t,g)));
  Theorem normal=fol_object_congruence(asCons,unary(image,B));
  Theorem range=chain(normal,exact(g,list_cons_image(s,x,t)));
  Theorem bound=rewrite(sc_right(props),fol_object_congruence(range,set_subset(B,ctx_lift(four))));
  Symbol left=set_singleton(x),right=unary(image,v),join=set_union2(left,right);
  Theorem head=subset_member(x,join,four,bound,
    subset_member(x,left,join,fol_align_conclusion(truth(g,set_union_inclusion(left,right,false)),set_subset(left,join)),truth(g,proof_symm(set_singleton_contains(x)))));
  Theorem subset=apply(truth(g,set_subset_transitive(right,join,four)),sc_join(fol_align_conclusion(truth(g,set_union_inclusion(left,right,true)),set_subset(right,join)),bound));
  Theorem tail=fol_rewrite_reverse(sc_join(list(s,"to-list-valid",t,Y,g),subset),opened(word,v,v));
  Theorem small=rewrite(cw,fol_object_congruence(split,unary(word,B)));
  Theorem big=sc_word_cons(s,x,second,head,sc_word_cons(s,z,v,xor_typed(s,x,a,g),tail));

  Symbol y=term(require_list_head_or(s),v,x),rest=term(path,v,x);
  Theorem original=chain(sc_left(dims),chain(fol_object_congruence(split,unary(trace,B)),sc_cycle(s,x,v,small)));
  Theorem parts=rewrite(original,list(s,"list-cons-equality",pair(c,u),pair(term(xor,x,y),rest),g));
  Theorem first=chain(fact(s,"color-xor-cancel",x,a,g),nonzero_clamping(s,a,sc_left(letters)));
  Theorem next=chain(sc_under(fact(s,"color-xor-commutative",x,a,g),xor,y,false),
    fact(s,"color-xor-associative",pair(a,x),y,g));
  next=chain(next,sc_under(logic_eq_symmetry(sc_left(parts)),xor,a,true));
  next=chain(next,chain(fact(s,"color-xor-cancel",a,b,g),nonzero_clamping(s,b,sc_left(sc_right(letters)))));
  Theorem headz=list(s,"list-head-or-cons",pair(z,v),x,g);
  Theorem readA=chain(sc_under(headz,xor,x,true),first);
  Theorem readB=chain(fact(s,"color-path-trace-cons",pair(z,v),x,g),sc_under(next,cons,rest,false));
  Theorem tailEq=chain(logic_eq_symmetry(list(s,"list-cons-normalized",b,rest,g)),sc_under(logic_eq_symmetry(sc_right(parts)),cons,b,true));
  readB=chain(readB,chain(tailEq,list(s,"list-cons-normalized",b,u,g)));
  Theorem actual=chain(sc_cycle(s,x,second,big),chain(sc_under(readA,cons,term(path,second,x),false),sc_under(readB,cons,a,true)));

  Theorem support=sc_left(sc_right(sc_right(info)));
  Theorem oldId=list_identity(s,old,sc_left(info));
  Theorem onNorm=rewrite(support,fol_object_congruence(logic_eq_symmetry(oldId),set_subset(unary(image,B),ctx_lift(nz))));
  Theorem onTail=sc_right(rewrite(onNorm,fact(s,"color-trace-support-cons",c,u,g)));
  Theorem onB=rewrite(sc_join(sc_left(sc_right(letters)),onTail),logic_eq_symmetry(fact(s,"color-trace-support-cons",b,u,g)));
  Theorem onA=rewrite(sc_join(sc_left(letters),onB),logic_eq_symmetry(fact(s,"color-trace-support-cons",a,inner,g)));
  Theorem outId=list_identity(s,out,list(s,"list-cons-valid",a,inner,g));
  Theorem proper=rewrite(onA,fol_object_congruence(chain(outId,logic_eq_symmetry(actual)),set_subset(unary(image,B),ctx_lift(nz))));
  Theorem member=apply(fact(s,"color-trace-space",newWord,Y,g),sc_join(big,proper));
  member=move_point(unary(space,unary(len,newWord)),member,actual);
  Theorem newLen=chain(list(s,"list-cons-length",x,second,g),fol_object_congruence(list(s,"list-cons-length",z,v,g),unary(ns,B)));
  Theorem prior=chain(fol_object_congruence(split,unary(len,B)),list(s,"list-cons-length",x,v,g));
  Theorem step=chain(newLen,fol_object_congruence(chain(logic_eq_symmetry(prior),sc_right(dims)),unary(ns,B)));
  Theorem longer=chain(step,fol_object_congruence(sc_left(sc_right(info)),unary(ns,B)));
  Theorem full=move_set(out,member,fol_object_congruence(longer,unary(space,B)));
  Theorem self=chain(list(s,"list-cons-length",a,inner,g),fol_object_congruence(list(s,"list-cons-length",b,u,g),unary(ns,B)));
  self=chain(self,fol_object_congruence(logic_eq_symmetry(list(s,"list-cons-length",c,u,g)),unary(ns,B)));
  Theorem typed=move_set(out,member,fol_object_congruence(chain(step,logic_eq_symmetry(self)),unary(space,B)));
  return sc_join(full,sc_join(typed,four_color_trace_space_self(s,old,Y,initial)));
}
static Theorem split_size(DefinitionState*s,Theorem input){
  FolOperator extra[]={{require_color_path_trace(s),0,2},{require_list_head_or(s),0,2},{require_list_tail(s),0,1}};
  FolFold f[3];fol_operators_begin(f,3,extra);
  Theorem r=sc_size_inner(s,input);
  fol_operators_end(f,3);return r;
}
