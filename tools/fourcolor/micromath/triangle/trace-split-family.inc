/* Q is the subset of traceSpace(m) containing exactly the typed
 * decompositions with merged word in P. Both halves share the suffix. */
typedef struct {
  Symbol src,dst,domain,space,predicate;
} SplitSet;
static SplitSet split_set(DefinitionState *s,Symbol P,Symbol n,Symbol m){
  Symbol z=context.Bvar0,a=p0(p0(z)),b=p1(p0(z)),u=p1(z),cons=require_list_cons(s);
  Symbol nz=require_nonzero_colors(s),space=require_trace_space(s),len=require_list_length(s);
  Symbol in=term(cons,term(require_four_color_xor(s),a,b),u),out=term(cons,a,term(cons,b,u));
  Symbol valid=both(set_in(out,unary(space,unary(len,out))),set_in(in,unary(space,unary(len,in))));
  Symbol cols=both(set_in(a,nz),both(set_in(b,nz),neg(eq_value(a,b))));
  Symbol projected=both(set_in(in,ctx_lift(ctx_lift(P))),eq_value(ctx_lift(z),out));
  Symbol pred=quant_exists_and(both(valid,cols),projected);
  Symbol whole=unary(space,m),Q=term(require_select(s),whole,pred);
  return (SplitSet){P,Q,unary(space,n),whole,pred};
}
static Theorem split_selected(const SplitSet *v,Symbol w){
  Theorem member=set_select_membership(w,v->space,v->predicate);
  Theorem eval=proof_congruence(boolean.And,proof_refl(set_in(w,v->space)),fol_evaluate(w,v->predicate));
  return proof_trans(member,eval);
}
static ThmBody split_test(Symbol formula,Symbol witness){
  return view(get_thm(fol_evaluate(witness,fol_body(formula,false)))->f,boolean.Impl);
}
static Theorem split_supply(DefinitionState *s,Theorem input,Symbol goal){
  Symbol closed=require_kempe_closed(s),rename=require_trace_palette(s);
  Symbol g=get_thm(input)->x,P=fol_witness(goal,false);
  ThmBody row=split_test(goal,P);
  Symbol h=both(g,row.x);
  Theorem source=logic_and_right(logic_assume(h));
  Theorem old=open_fact(source,opened(closed,X,P)),inside=logic_and_left(old);
  Theorem palettes=logic_and_left(logic_and_right(old));
  SplitSet v=split_set(s,P,X,Y);
  ThmBody target=view(get_thm(fol_evaluate(v.dst,fol_body(row.y,true)))->f,boolean.And);
  ThmBody shape=view(target.x,boolean.And),spec=view(target.y,boolean.And);

  Symbol w=fol_witness(spec.x,false);
  ThmBody add=split_test(spec.x,w);
  Symbol ga=both(h,add.x);
  Theorem adding=logic_and_right(logic_assume(ga));
  Theorem oldWord=logic_and_right(adding),letters=logic_and_left(adding);
  Symbol t=view(get_thm(oldWord)->y,sets.In).x;
  Theorem typed=subset_member(t,P,v.domain,inside,oldWord);
  Theorem sizes=apply(fol_all_eliminate(logic_weaken(ga,logic_and_left(input)),w),
                      bool_implications_conjoin(letters,typed));
  Symbol u=view(add.y,sets.In).x;
  Theorem selection=split_selected(&v,u);
  Symbol exists=view(get_thm(selection)->f,boolean.And).y;
  Theorem props=bool_implications_conjoin(logic_and_right(sizes),letters);
  Theorem back=bool_implications_conjoin(oldWord,truth(ga,eq_reflexive(u)));
  Theorem example=fol_exists_intro(exists,w,bool_implications_conjoin(props,back));
  Theorem insert=fol_rewrite_reverse(bool_implications_conjoin(logic_and_left(sizes),example),selection);
  Theorem intro=fol_all_intro(spec.x,logic_curry(insert));

  Symbol x=fol_witness(spec.y,false);
  ThmBody remove=split_test(spec.y,x);
  Symbol gr=both(h,remove.x);
  Theorem found=open_fact(logic_and_right(logic_assume(gr)),split_selected(&v,x));
  Theorem elim=fol_all_intro(spec.y,logic_curry(logic_and_right(found)));

  Symbol y=fol_witness(shape.y,false);
  ThmBody pal=split_test(shape.y,y);
  Symbol gp=both(h,pal.x);
  Theorem contextPair=logic_and_right(logic_assume(gp));
  Theorem point=logic_and_left(contextPair),permutation=logic_and_right(contextPair);
  Symbol pi=p1(y);
  Theorem decomposed=apply(fol_all_eliminate(logic_weaken(gp,elim),p0(y)),point);
  Symbol packed=fol_witness(get_thm(decomposed)->y,true);
  Theorem facts=fol_exists_eliminate(decomposed);
  Theorem cols=logic_and_right(logic_and_left(facts)),rep=logic_and_right(facts);
  Theorem present=logic_and_left(rep),same=logic_and_right(rep);
  Symbol before=view(get_thm(present)->y,sets.In).x;
  Theorem inSpace=subset_member(before,P,v.domain,inside,present);
  Theorem action=apply(fol_all_eliminate(logic_weaken(gp,logic_and_right(input)),pair(packed,pi)),
    bool_implications_conjoin(bool_implications_conjoin(cols,inSpace),permutation));
  Theorem renamed=apply(fol_all_eliminate(logic_weaken(gp,palettes),pair(before,pi)),
    bool_implications_conjoin(present,permutation));
  Symbol after=fol_witness(get_thm(action)->y,true);
  Theorem changed=fol_exists_eliminate(action),equations=logic_and_right(changed);
  Theorem newMember=move_point(P,renamed,logic_and_left(equations));
  Theorem put=apply(fol_all_eliminate(logic_weaken(gp,intro),after),
    bool_implications_conjoin(logic_and_left(changed),newMember));
  Symbol relabel=term(rename,context.Bvar0,ctx_lift(pi));
  Theorem eq=chain(fol_object_congruence(same,relabel),logic_and_right(equations));
  Theorem result=move_point(v.dst,put,logic_eq_symmetry(eq));
  Theorem palette=fol_all_intro(shape.y,logic_curry(result));
  Theorem subset=truth(h,set_select_subset(v.space,v.predicate));
  Theorem assembled=bool_implications_conjoin(bool_implications_conjoin(subset,palette),
    bool_implications_conjoin(intro,elim));
  Theorem supplied=fol_exists_intro(row.y,v.dst,assembled);
  return fol_all_intro(goal,logic_curry(supplied));
}
static Theorem split_from_local(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,len=require_list_length(s);
  Symbol n=unary(len,p1(p0(X))),m=unary(len,p1(p1(X)));
  Theorem supply=apply(fact(s,"trace-split-supply",n,m,g),logic_and_left(input));
  return apply(fact(s,"diagram-split-good",X,Y,g),bool_implications_conjoin(supply,logic_and_right(input)));
}

/* Q is specified extensionally, with no switch hypothesis. Decompose
 * an arbitrary Q member and invoke the one-witness switch lemma. */
static Theorem split_family_closed(DefinitionState *s,Theorem input,Symbol goal){
  Symbol g=get_thm(input)->x,closed=require_kempe_closed(s),sw=require_trace_switch_witness(s);
  Theorem old=logic_and_left(input),data=logic_and_right(input);
  Theorem geometry=logic_and_left(data),parts=logic_and_right(data);
  ThmBody orig=view(get_thm(old)->y,closed),dest=view(goal,closed);
  Theorem oldBody=open_fact(old,opened(closed,orig.x,orig.y));
  Theorem switches=logic_and_right(logic_and_right(oldBody));
  Theorem def=opened(closed,dest.x,dest.y);
  ThmBody top=view(get_thm(def)->f,boolean.And),rest=view(top.y,boolean.And);
  Symbol w=fol_witness(rest.y,false);
  ThmBody row=view(get_thm(fol_evaluate(w,fol_body(rest.y,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem selected=logic_and_right(logic_assume(h));
  Theorem member=logic_and_left(selected),direction=logic_and_right(selected);
  Symbol d=view(get_thm(direction)->y,sets.In).x;
  Theorem elim=logic_weaken(h,logic_and_right(parts));
  Theorem rep=apply(fol_all_eliminate(elim,p0(w)),member);
  Symbol split=fol_witness(get_thm(rep)->y,true);
  Theorem evidence=fol_exists_eliminate(rep);
  Theorem fields=logic_and_left(evidence),domain=logic_and_right(evidence);
  Theorem original=logic_and_left(domain),same=logic_and_right(domain);
  Symbol t=view(get_thm(original)->y,sets.In).x;
  Theorem exists=apply(fol_all_eliminate(logic_weaken(h,switches),pair(t,d)),
                       bool_implications_conjoin(original,direction));
  Theorem oldSwitch=opened(sw,orig.y,pair(t,d));
  Theorem prior=fol_rewrite_reverse(fol_align_conclusion(exists,get_thm(oldSwitch)->f),oldSwitch);
  Theorem args=bool_implications_conjoin(logic_weaken(h,logic_and_left(parts)),
               bool_implications_conjoin(original,prior));
  Theorem premise=bool_implications_conjoin(logic_and_left(fields),
    bool_implications_conjoin(logic_and_right(fields),bool_implications_conjoin(direction,args)));
  Theorem lift=apply(fact(s,"trace-switch-split",split,pair(d,pair(orig.y,dest.y)),h),premise);
  Symbol body=term(sw,ctx_lift(dest.y),pair(context.Bvar0,ctx_lift(d)));
  Theorem moved=rewrite(logic_and_right(lift),fol_object_congruence(logic_eq_symmetry(same),body));
  Symbol actual=view(get_thm(member)->y,sets.In).x;
  Theorem done=open_fact(moved,opened(sw,dest.y,pair(actual,d)));
  Theorem all=fol_all_intro(rest.y,logic_curry(fol_align_conclusion(done,row.y)));
  Theorem fieldsQ=bool_implications_conjoin(logic_and_left(geometry),
    bool_implications_conjoin(logic_and_right(geometry),all));
  return fol_rewrite_reverse(fol_align_conclusion(fieldsQ,get_thm(def)->f),def);
}

/* Instantiate the universal condition in diagramGoodAtTrace only after
 * selecting the old family. The projection premise concerns proper graph
 * extensions, independently of any Kempe family or witness selection. */
static Theorem diagram_good_by_split(DefinitionState *s,Theorem input,Symbol goal){
  Symbol g=get_thm(input)->x,good=require_diagram_good_at_trace(s),closed=require_kempe_closed(s);
  Symbol ext=require_diagram_extension_at_trace(s);
  Theorem rest=logic_and_right(input),start=logic_and_right(rest),more=logic_and_right(start);
  Theorem valid=logic_and_left(start),letters=logic_and_left(more),given=logic_and_right(more);
  ThmBody small=view(goal,good),large=view(get_thm(given)->y,good);
  Theorem def=opened(good,small.x,small.y);
  ThmBody want=view(get_thm(def)->f,boolean.And);
  Symbol P=fol_witness(want.y,false);
  ThmBody row=view(get_thm(fol_evaluate(P,fol_body(want.y,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem condition=logic_and_right(logic_assume(h)),old=logic_and_left(condition);
  ThmBody args=view(get_thm(old)->y,closed);
  Theorem supply=apply(fol_all_eliminate(logic_weaken(h,logic_and_left(input)),P),old);
  Symbol Q=fol_witness(get_thm(supply)->y,true);
  Theorem fibre=fol_exists_eliminate(supply),parts=logic_and_right(fibre);
  Symbol m=unary(require_list_length(s),p1(large.x));
  Theorem closure=apply(fact(s,"trace-family-split-closed",pair(args.x,P),pair(m,Q),h),
                       bool_implications_conjoin(old,fibre));
  Theorem included=apply(fol_all_eliminate(logic_and_left(parts),Y),
    bool_implications_conjoin(logic_weaken(h,letters),logic_and_right(condition)));
  Theorem upper=open_fact(logic_weaken(h,given),opened(good,large.x,large.y));
  Theorem hit=apply(fol_all_eliminate(logic_and_right(upper),Q),
                    bool_implications_conjoin(closure,included));
  Symbol t=fol_witness(get_thm(hit)->y,true);
  Theorem pairHit=fol_exists_eliminate(hit);
  Theorem rep=apply(fol_all_eliminate(logic_and_right(parts),t),logic_and_left(pairHit));
  Symbol split=fol_witness(get_thm(rep)->y,true);
  Theorem evidence=fol_exists_eliminate(rep);
  Theorem fields=logic_and_left(evidence),result=logic_and_right(evidence);
  Theorem member=logic_and_left(result),same=logic_and_right(result);
  Symbol body=term(ext,ctx_lift(large.x),context.Bvar0);
  Theorem realized=rewrite(logic_and_right(pairHit),fol_object_congruence(same,body));
  Theorem restrictLaw=fol_all_eliminate(logic_weaken(h,logic_and_left(rest)),split);
  Theorem projected=apply(restrictLaw,bool_implications_conjoin(fields,realized));
  Symbol merged=view(get_thm(member)->y,sets.In).x;
  Theorem extension=fol_exists_intro(row.y,merged,bool_implications_conjoin(member,projected));
  Theorem all=fol_all_intro(want.y,logic_curry(extension));
  return fol_rewrite_reverse(bool_implications_conjoin(valid,all),def);
}
