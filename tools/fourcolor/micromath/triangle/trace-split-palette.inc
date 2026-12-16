/* A permutation p of the four vertices acts on differences by
 * F(d) = p(0) XOR p(d). We map the suffix once, even though its
 * positions in the two cyclic lists differ by one. */
static void sc_palette_prepare(DefinitionState*s){
  const char *laws[]={"trace-split-size","trace-space-shape","color-palette-affine-on",
     "color-xor-zero","color-xor-commutative","color-xor-associative","color-xor-target",
     "color-xor-cancel","to-color-identity"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);i++)(void)four_color_finitary_fact(s,laws[i],X,Y);
  (void)list_truth(s,"list-map-cons",X,Y);(void)list_truth(s,"to-list-identity",X,Y);
  (void)four_color_clamp_digit(s,0);(void)four_color_member(s,X);(void)four_color_xor_clamp(s);
  (void)fun_injective_values(X,X,Y);(void)fun_apply_range(X,Y);
}
static Theorem sc_in_four(DefinitionState*s,Symbol x,Theorem nz){
  Theorem m=truth(get_thm(nz)->x,four_color_member(s,x));
  return move_point(require_four_colors(s),m,nonzero_clamping(s,x,nz));
}

static Theorem sc_map(const Palette*p,Symbol t,Symbol body,Theorem valid){
  DefinitionState*s=p->s;Symbol g=p->g,at=p->at,normal=require_to_list(s),i=context.Bvar0,q=ctx_lift(p->p);
  Symbol len=require_list_length(s),graph=require_function_graph(s);
  Theorem info=apply(fact(s,"trace-space-shape",t,unary(len,t),g),valid);
  Theorem fixed=sc_right(sc_right(sc_right(info)));
  Theorem action=palette_graph_transport(s,t,p->p,fixed,p->perm);
  Symbol value=term(p->xor,term(at,q,boolean.False),term(at,q,term(at,ctx_lift(unary(normal,t)),i)));
  Symbol raw=term(graph,unary(len,t),value);
  Theorem definition=opened(require_list_map(s),t,body);
  definition=proof_trans(definition,fol_equal(get_thm(definition)->f,raw));
  Symbol r=ctx_lift(q);
  Symbol changed=term(p->xor,term(at,r,boolean.False),term(at,r,term(at,ctx_lift(i),i)));
  Symbol contextGraph=term(graph,ctx_lift(unary(len,t)),changed);
  Theorem eq=fol_object_congruence(list_identity(s,t,sc_left(info)),contextGraph);
  return chain(action,logic_eq_symmetry(chain(exact(g,definition),eq)));
}
static Theorem sc_palette_inner(DefinitionState*s,Theorem input,Symbol goal){
  Symbol g=get_thm(input)->x,Z=boolean.False,B=context.Bvar0,cons=require_list_cons(s),
      map=require_list_map(s),xor=require_four_color_xor(s),a=p0(p0(X)),b=p1(p0(X)),u=p1(X),
      c=term(xor,a,b),pi=p1(Y);
  Theorem premise=sc_left(input),letters=sc_left(premise);
  Theorem valid=sc_right(apply(fact(s,"trace-split-size",X,p0(Y),g),premise));
  Palette p=palette(s,pi,sc_right(input));
  Symbol k=palette_value(&p,Z),x=palette_value(&p,a),y=palette_value(&p,b),
    fa=term(xor,k,x),fb=term(xor,k,y),fc=term(xor,k,palette_value(&p,c));
  Theorem nzA=sc_left(letters),nzB=sc_left(sc_right(letters));
  Theorem aIn=sc_in_four(s,a,nzA),bIn=sc_in_four(s,b,nzB);
  Theorem zeroIn=move_point(p.four,truth(g,four_color_member(s,Z)),exact(g,four_color_clamp_digit(s,0)));
  Theorem kIn=palette_typed(&p,Z,zeroIn),xIn=palette_typed(&p,a,aIn),yIn=palette_typed(&p,b,bIn);
  Theorem diff=palette_distinct(&p,a,b,aIn,bIn,sc_right(sc_right(letters)));
  Theorem apart=shift_distinct(s,x,y,k,xIn,yIn,diff);
  Theorem xk=palette_distinct(&p,a,Z,aIn,zeroIn,color_nonzero_denial(s,a,nzA));
  Theorem yk=palette_distinct(&p,b,Z,bIn,zeroIn,color_nonzero_denial(s,b,nzB));
  Theorem nza=move_point(require_nonzero_colors(s),xor_pair_nonzero(s,x,k,xIn,kIn,xk),fact(s,"color-xor-commutative",x,k,g));
  Theorem nzb=move_point(require_nonzero_colors(s),xor_pair_nonzero(s,y,k,yIn,kIn,yk),fact(s,"color-xor-commutative",y,k,g));
  Theorem typed=sc_join(nza,sc_join(nzb,apart));
  Theorem ab=apply(fact(s,"color-palette-affine-on",pair(a,b),pi,g),sc_join(p.perm,sc_join(aIn,bIn)));
  Theorem sum=chain(sc_under(fact(s,"color-xor-commutative",k,x,g),xor,fb,false),
                    fact(s,"color-xor-associative",pair(x,k),fb,g));
  Theorem cancel=chain(fact(s,"color-xor-cancel",k,y,g),color_fixed(s,y,yIn));
  sum=chain(chain(sum,sc_under(cancel,xor,x,true)),ab);
  Symbol body=term(xor,ctx_lift(k),term(p.at,ctx_lift(pi),B)),tail=term(map,u,body);
  Symbol old=term(cons,c,u),inner=term(cons,b,u),big=term(cons,a,inner);
  Theorem oldMap=sc_map(&p,old,body,sc_right(valid));
  Theorem bigMap=sc_map(&p,big,body,sc_left(valid));
  Theorem lineC=fol_align_conclusion(list(s,"list-map-cons",pair(c,u),body,g),
    eq_value(term(map,old,body),term(cons,fc,tail)));
  Theorem lineA=fol_align_conclusion(list(s,"list-map-cons",pair(a,inner),body,g),
    eq_value(term(map,big,body),term(cons,fa,term(map,inner,body))));
  Theorem lineB=fol_align_conclusion(list(s,"list-map-cons",pair(b,u),body,g),
    eq_value(term(map,inner,body),term(cons,fb,tail)));
  Theorem before=chain(chain(oldMap,lineC),sc_under(logic_eq_symmetry(sum),cons,tail,false));
  Theorem after=chain(chain(bigMap,lineA),sc_under(lineB,cons,fa,true));
  return fol_exists_intro(goal,pair(pair(fa,fb),tail),sc_join(typed,sc_join(before,after)));
}
static Theorem sc_palette(DefinitionState*s,Theorem input,Symbol goal){
  FolOperator op={require_list_map(s),2,2};FolFold fold;fol_operators_begin(&fold,1,&op);
  Theorem out=sc_palette_inner(s,input,goal);
  fol_operators_end(&fold,1);return out;
}

/* With both trace laws derived, the only geometric obligations are a
 * single new boundary position and restriction of proper extensions. */
static Theorem sc_project(DefinitionState*s,Theorem input){
  Symbol g=get_thm(input)->x,r=p1(p0(X)),n=unary(require_list_length(s),r);
  Theorem rule=fact(s,"diagram-split-local",X,Y,g);
  ThmBody guards=view(view(get_thm(rule)->y,boolean.Impl).x,boolean.And);
  ThmBody bothLaws=view(guards.x,boolean.And);
  Symbol row=fol_witness(bothLaws.x,false);
  Symbol h=both(g,split_test(bothLaws.x,row).x);
  Theorem typed=apply(fact(s,"trace-split-size",row,n,h),sc_right(logic_assume(h)));
  Theorem natural=apply(arithmetic(s,"to-nat-identity",n,Y,h),list(s,"list-length-natural",r,Y,h));
  Theorem length=chain(fol_object_congruence(natural,unary(require_natural_successor(s),context.Bvar0)),
    logic_eq_symmetry(logic_weaken(h,sc_left(input))));
  Theorem moved=move_set(view(get_thm(sc_left(typed))->y,sets.In).x,sc_left(typed),
    fol_object_congruence(length,unary(require_trace_space(s),context.Bvar0)));
  Theorem size=fol_all_intro(bothLaws.x,logic_curry(sc_join(moved,sc_right(typed))));
  Symbol choice=fol_witness(bothLaws.y,false);
  Theorem pal=fol_all_intro(bothLaws.y,fact(s,"trace-split-palette",p0(choice),pair(n,p1(choice)),g));
  return apply(rule,sc_join(sc_join(size,pal),sc_right(input)));
}
