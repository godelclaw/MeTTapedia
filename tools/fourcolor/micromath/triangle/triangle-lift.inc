/* There are four labels and at most three forbidden ones. Prove this
 * once, independently of any graph and without a search over traces. */
static void tl_spare_prepare(DefinitionState*s){
  (void)four_color_finitary_fact(s,"color-cases",X,Y);
  (void)four_color_member(s,X);
  for(unsigned i=0;i<4;i++){
    (void)four_color_clamp_digit(s,i);
    for(unsigned j=0;j<4;j++)(void)four_color_digit_equal(s,i,j);
  }
}
typedef struct {DefinitionState*s;Symbol goal;Theorem at[3],apart;unsigned digit[3];} TriangleSpare;
static Theorem tl_select(TriangleSpare*v,Symbol g,unsigned i){
  DefinitionState*s=v->s;
  if(i==2 && v->digit[0]==v->digit[1]){
    Theorem same=chain(logic_weaken(g,v->at[0]),logic_eq_symmetry(logic_weaken(g,v->at[1])));
    return contradict(same,logic_weaken(g,v->apart),v->goal);
  }
  if(i==3){
    unsigned d=0;
    while(d==v->digit[0]||d==v->digit[1]||d==v->digit[2])d++;
    Symbol c=four_color_digit(s,d),four=require_four_colors(s);
    Theorem in=move_point(four,truth(g,four_color_member(s,c)),exact(g,four_color_clamp_digit(s,d)));
    Theorem out[3];
    for(unsigned j=0;j<3;j++){
      Theorem eq=sc_under(logic_weaken(g,v->at[j]),equality_axioms.Eq,c,true);
      Theorem back=fol_object_congruence(logic_eq_symmetry(eq),neg(context.Bvar0));
      out[j]=rewrite(digit_distinct(s,d,v->digit[j],g),back);
    }
    return fol_exists_intro(v->goal,c,sc_join(in,sc_join(out[0],sc_join(out[1],out[2]))));
  }
  Symbol raw[]={p0(X),p1(X),Y};
  Theorem options=fact(s,"color-cases",raw[i],Y,g),branch[2];
  Symbol val=unary(require_to_four_color(s),raw[i]),e[4];
  for(unsigned n=0;n<4;n++)e[n]=eq_value(val,four_color_digit(s,n));
  Symbol halves[]={term(boolean.Or,e[0],e[1]),term(boolean.Or,e[2],e[3])};
  options=fol_align_conclusion(options,term(boolean.Or,halves[0],halves[1]));
  for(unsigned a=0;a<2;a++){
    Symbol h=both(g,halves[a]);Theorem pairOf=sc_right(logic_assume(h)),leaf[2];
    ThmBody choices=view(get_thm(pairOf)->y,boolean.Or);
    for(unsigned b=0;b<2;b++){
      Symbol q=both(h,b?choices.y:choices.x);
      v->digit[i]=2*a+b;v->at[i]=sc_right(logic_assume(q));
      leaf[b]=tl_select(v,q,i+1);
    }
    branch[a]=logic_or_cases(pairOf,leaf[0],leaf[1]);
  }
  return logic_or_cases(options,branch[0],branch[1]);
}
static Theorem tl_spare(DefinitionState*s,Theorem input,Symbol goal){
  TriangleSpare v={.s=s,.goal=goal,.apart=input};
  FolFold f;FolOperator op={require_four_colors(s),0,0};fol_operators_begin(&f,1,&op);
  Theorem result=tl_select(&v,get_thm(input)->x,0);
  fol_operators_end(&f,1);return result;
}

typedef struct {
  TriangleChart j;
  Symbol m,n,inverse,w,spare;
  Theorem spareIn,avoids,extra,old;
} TriangleLift;
static void tl_prepare(DefinitionState*s,bool transfer){
  if(transfer){
    (void)four_color_finitary_fact(s,"diagram-triangle-lift",X,Y);
    (void)four_color_finitary_fact(s,"diagram-triangle-repair",X,Y);
    (void)four_color_finitary_fact(s,"trace-split-size",X,Y);
    (void)list_truth(s,"list-cons-length",X,Y);
    (void)list_truth(s,"list-length-natural",X,Y);
    (void)arithmetic(s,"to-nat-identity",X,Y,boolean.True);
    return;
  }
  chart_prepare(s,false);
  const char *laws[]={"color-avoid-three","color-xor-zero","color-xor-target"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);i++)(void)four_color_finitary_fact(s,laws[i],X,Y);
  (void)four_color_xor_clamp(s);(void)four_color_clamp_digit(s,0);
}
static Theorem tl_entry(TriangleLift*v,Symbol u,Theorem member,Theorem test,bool isZ){
  TriangleChart*j=&v->j;
  Symbol at=j->at,no=term(at,j->f,term(at,v->inverse,u));
  Theorem pick=four_color_walkup_choose(eq_value(u,j->z),v->spare,no,isZ,test);
  return chain(function_list_entry(j->s,j->k,u,member),pick);
}
/* Every inherited position reads the *same* original assignment. */
static Theorem tl_back(void*data,Symbol u,Theorem member){
  TriangleLift*v=data;TriangleChart*j=&v->j;Symbol g=get_thm(member)->x;
  Theorem map=logic_weaken(g,sc_right(sc_left(j->chart)));
  Theorem inv=logic_weaken(g,sc_left(sc_right(v->extra)));
  Theorem hit=apply(fol_all_eliminate(map,u),member);
  Theorem row=apply(fol_all_eliminate(inv,u),member);
  Theorem read=tl_entry(v,term(j->at,j->h,u),hit,sc_left(row),false);
  return logic_eq_symmetry(chain(read,sc_under(sc_right(row),j->at,j->f,true)));
}
static Theorem tl_z(TriangleLift*v){
  TriangleChart*j=&v->j;
  Theorem mem=sc_left(sc_left(v->extra));
  Theorem entry=tl_entry(v,j->z,mem,truth(j->guard,eq_reflexive(j->z)),true);
  return chain(fol_object_congruence(entry,unary(j->clamp,context.Bvar0)),color_fixed(j->s,v->spare,v->spareIn));
}
static Theorem tl_different(TriangleLift*v,Symbol u,Theorem member){
  TriangleChart*j=&v->j;
  Symbol a=tc_colour(j,j->f,u),b=tc_colour(j,j->f,j->y),eq=eq_value(a,b),h=both(j->guard,eq);
  Theorem old=apply(fol_all_eliminate(v->old,pair(u,j->y)),sc_left(member));
  Theorem hit=rewrite(sc_right(logic_assume(h)),logic_weaken(h,old));
  return reject(eq,contradict(hit,logic_weaken(h,sc_right(member)),boolean.False));
}
static Theorem tl_inherited(TriangleLift*v,Symbol g,Symbol u,Symbol t,Theorem ends){
  TriangleChart*j=&v->j;
  Theorem pre=sc_right(logic_assume(g)),outside=sc_left(pre);
  Symbol a=term(j->at,v->inverse,u),b=term(j->at,v->inverse,t);
  Theorem old=apply(fol_all_eliminate(logic_weaken(g,v->old),pair(a,b)),sc_left(sc_right(pre)));
  Theorem left=tl_entry(v,u,logic_weaken(g,sc_left(ends)),sc_left(outside),false);
  Theorem right=tl_entry(v,t,logic_weaken(g,sc_right(ends)),sc_right(outside),false);
  Symbol clamp=unary(j->clamp,context.Bvar0);
  Theorem compare=tc_binary(equality_axioms.Eq,fol_object_congruence(left,clamp),fol_object_congruence(right,clamp));
  return chain(chain(compare,old),sc_right(sc_right(pre)));
}
static Theorem tl_neighbour(TriangleLift*v,Symbol g,unsigned which){
  TriangleChart*j=&v->j;
  Theorem ends=sc_left(sc_right(sc_right(j->chart)));
  Theorem members[]={sc_left(ends),sc_right(ends),sc_right(sc_left(v->extra))};
  Theorem avoided[]={sc_left(v->avoids),sc_left(sc_right(v->avoids)),sc_right(sc_right(v->avoids))};
  Symbol points[]={j->x,j->y,v->w};
  Theorem read=tl_back(v,points[which],logic_weaken(g,members[which]));
  Theorem pos=sc_under(sc_right(logic_assume(g)),j->at,j->k,true);
  Theorem eq=fol_object_congruence(chain(read,logic_eq_symmetry(pos)),unary(j->clamp,context.Bvar0));
  return rewrite(logic_weaken(g,avoided[which]),fol_object_congruence(
    sc_under(eq,equality_axioms.Eq,v->spare,true),neg(context.Bvar0)));
}
static Theorem tl_incident(TriangleLift*v,Symbol g,Symbol eq,bool reverse,Theorem spare){
  TriangleChart*j=&v->j;
  Theorem which=sc_right(logic_assume(g)),neighbours=sc_right(which);
  ThmBody forks=view(get_thm(neighbours)->y,boolean.Or),last=view(forks.y,boolean.Or);
  Symbol rest=both(g,forks.y);
  Theorem x=tl_neighbour(v,both(g,forks.x),0),y=tl_neighbour(v,both(rest,last.x),1);
  Theorem w=tl_neighbour(v,both(rest,last.y),2);
  Theorem neq=logic_or_cases(neighbours,x,logic_or_cases(sc_right(logic_assume(rest)),y,w));
  Theorem pos=sc_under(sc_left(which),j->at,j->k,true);
  Theorem read=chain(fol_object_congruence(pos,unary(j->clamp,context.Bvar0)),logic_weaken(g,spare));
  Symbol h=both(g,eq);
  Theorem same=sc_right(logic_assume(h));
  if(reverse)same=logic_eq_symmetry(same);
  same=chain(logic_eq_symmetry(logic_weaken(h,read)),same);
  return reject(eq,contradict(same,logic_weaken(h,neq),boolean.False));
}
static Theorem tl_edges(TriangleLift*v){
  TriangleChart*j=&v->j;DefinitionState*s=j->s;
  Theorem def=opened(require_graph_contract_coloring(s),pair(j->K,v->n),j->k);
  Symbol all=get_thm(def)->f,p=fol_witness(all,false),u=p0(p),t=p1(p);
  ThmBody clause=split_test(all,p);
  Symbol h=both(j->guard,clause.x);
  Theorem every=logic_weaken(h,sc_right(sc_right(v->extra)));
  Theorem row=apply(fol_all_eliminate(every,p),sc_right(logic_assume(h)));
  Theorem cases=sc_right(row);
  ThmBody parts=view(get_thm(cases)->y,boolean.Or);
  Theorem old=tl_inherited(v,both(h,parts.x),u,t,sc_left(row));
  Symbol g=both(h,parts.y);
  Theorem edge=sc_right(logic_assume(g)),free=sc_left(edge),ways=sc_right(edge);
  ThmBody dirs=view(get_thm(ways)->y,boolean.Or),target=view(clause.y,equality_axioms.Eq);
  Symbol eq=eq_value(tc_colour(j,j->k,u),tc_colour(j,j->k,t));
  Theorem spare=tl_z(v);
  Theorem l=tl_incident(v,both(g,dirs.x),eq,false,spare);
  Theorem r=tl_incident(v,both(g,dirs.y),eq,true,spare);
  Theorem neq=logic_or_cases(ways,l,r);
  Symbol a=both(g,eq),b=both(g,target.y);
  Theorem forward=contradict(sc_right(logic_assume(a)),logic_weaken(a,neq),target.y);
  Theorem backward=contradict(sc_right(logic_assume(b)),logic_weaken(b,free),eq);
  Theorem fresh=logic_equivalence(logic_curry(forward),logic_curry(backward));
  Theorem bothCases=logic_or_cases(cases,fol_align_conclusion(old,clause.y),fol_align_conclusion(fresh,clause.y));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(bothCases)),def);
}
static Theorem tl_letters(TriangleLift*v,TrianglePrefix p,Theorem apart){
  TriangleChart*j=&v->j;DefinitionState*s=j->s;Symbol g=j->guard;
  Symbol x=tc_colour(j,j->k,j->hx),y=tc_colour(j,j->k,j->hy),z=tc_colour(j,j->k,j->z);
  Theorem inX=truth(g,four_color_member(s,term(j->at,j->k,j->hx)));
  Theorem inY=truth(g,four_color_member(s,term(j->at,j->k,j->hy)));
  Theorem inZ=truth(g,four_color_member(s,term(j->at,j->k,j->z)));
  Symbol neq=neg(context.Bvar0),eq=equality_axioms.Eq;
  Theorem xy=rewrite(apart,fol_object_congruence(tc_binary(eq,p.readX,p.readY),neq));
  Theorem newEnd=logic_eq_symmetry(tl_z(v));
  Theorem zx=rewrite(sc_left(v->avoids),fol_object_congruence(tc_binary(eq,newEnd,p.readX),neq));
  Theorem zy=rewrite(sc_left(sc_right(v->avoids)),fol_object_congruence(tc_binary(eq,newEnd,p.readY),neq));
  Theorem comm=fact(s,"color-xor-commutative",z,x,g);
  Theorem validA=move_point(require_nonzero_colors(s),xor_pair_nonzero(s,z,x,inZ,inX,zx),comm);
  Theorem validB=xor_pair_nonzero(s,z,y,inZ,inY,zy);
  Theorem separated=shift_distinct(s,x,y,z,inX,inY,xy);
  Theorem diff=rewrite(separated,fol_object_congruence(sc_under(comm,eq,p.b,false),neq));
  return sc_join(validA,sc_join(validB,diff));
}
/* One universal positive repair of contracted K inputs is sufficient.
 * This call uses no search for a smaller witness. */
static Theorem tl_transfer(TriangleChart*j,Theorem input){
  DefinitionState*s=j->s;
  Symbol g=j->guard,n=unary(j->len,j->R),space=require_trace_space(s),good=require_diagram_good_at_trace(s);
  Theorem lift=apply(fact(s,"diagram-triangle-lift",X,Y,g),sc_left(input));
  Symbol witness=fol_witness(get_thm(lift)->y,true),k=p0(witness),data=p1(witness);
  Theorem row=fol_exists_eliminate(lift),letters=sc_left(sc_right(row)),traces=sc_right(sc_right(row));
  Theorem before=sc_left(traces),after=sc_right(traces);
  Theorem old=move_point(unary(space,n),sc_left(sc_right(input)),before);
  Theorem split=apply(fact(s,"trace-split-size",data,n,g),sc_join(letters,old));
  Theorem natural=apply(arithmetic(s,"to-nat-identity",n,Y,g),list(s,"list-length-natural",j->R,Y,g));
  Theorem length=chain(fol_object_congruence(natural,unary(require_natural_successor(s),context.Bvar0)),
    logic_eq_symmetry(tc_length(j)));
  Theorem valid=move_set(view(get_thm(sc_left(split))->y,sets.In).x,sc_left(split),
    fol_object_congruence(length,unary(space,context.Bvar0)));
  valid=move_point(unary(space,unary(j->len,j->S)),valid,logic_eq_symmetry(after));
  Theorem parent=fol_all_eliminate(sc_right(sc_right(input)),k);
  Theorem supplied=apply(parent,sc_join(sc_left(row),valid));
  Theorem repaired=rewrite(supplied,sc_under(after,good,j->e,true));
  Theorem pass=sc_join(j->chart,sc_join(sc_join(old,letters),repaired));
  Theorem child=apply(fact(s,"diagram-triangle-repair",X,data,g),pass);
  return rewrite(child,sc_under(logic_eq_symmetry(before),good,j->d,true));
}
static Theorem tl_argument(DefinitionState*s,Theorem input,Symbol goal,bool transfer){
  FolOperator extra[]={{require_color_path_trace(s),0,2},{require_list_head_or(s),0,2},{require_list_map(s),2,2},
    {require_diagram_trace(s),0,2},{require_graph_contract_coloring(s),0,2},{require_diagram_good_at_trace(s),0,2},
    {require_four_colors(s),0,0},{require_nonzero_colors(s),0,0}};
  FolFold f[sizeof(extra)/sizeof(*extra)];fol_operators_begin(f,sizeof(extra)/sizeof(*extra),extra);
  Theorem base=transfer?sc_left(input):input;
  Symbol q=p1(Y);
  TriangleLift v={.j=chart_data(s,base),.m=p0(p0(Y)),.n=p1(p0(Y)),.inverse=p0(p0(q)),.w=p1(p0(q)),
    .extra=sc_left(sc_right(base))};
  TriangleChart*j=&v.j;
  if(transfer){
    Theorem out=tl_transfer(j,input);
    fol_operators_end(f,sizeof(extra)/sizeof(*extra));return out;
  }
  j->f=p1(q);j->oldEntry=tl_back;j->entries=&v;
  Theorem source=sc_right(sc_right(base));
  v.old=open_fact(sc_right(source),opened(require_graph_contract_coloring(s),pair(j->H,v.m),j->f));
  Theorem apart=tl_different(&v,j->x,sc_left(source));
  Symbol at=j->at,B=context.Bvar0;
  Theorem choose=apply(fact(s,"color-avoid-three",pair(term(at,j->f,j->x),term(at,j->f,j->y)),term(at,j->f,v.w),j->guard),apart);
  v.spare=fol_witness(get_thm(choose)->y,true);
  Theorem pick=fol_exists_eliminate(choose);
  v.spareIn=sc_left(pick);v.avoids=sc_right(pick);
  Symbol other=term(at,ctx_lift(j->f),term(at,ctx_lift(v.inverse),B));
  Symbol body=ite(eq_value(B,ctx_lift(j->z)),ctx_lift(v.spare),other);
  j->k=term(require_function_graph(s),p0(j->K),body);
  Theorem proper=tl_edges(&v);
  TrianglePrefix p=tc_prefix(j);
  Theorem letters=tl_letters(&v,p,apart);
  Symbol witness=pair(j->k,pair(pair(p.a,p.b),p.t));
  Theorem out=fol_exists_intro(goal,witness,sc_join(proper,sc_join(letters,sc_join(p.small,p.big))));
  fol_operators_end(f,sizeof(extra)/sizeof(*extra));return out;
}
