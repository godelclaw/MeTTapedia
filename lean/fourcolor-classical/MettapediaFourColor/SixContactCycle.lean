import MettapediaFourColor.FiveSixSeventeen

/-!
# The contact graph at equality

In a closed set of six split centres no induced pentagon of centres
can be filled. A filling five would miss just one centre. A missing
contact always has a companion, by the square chord property.
-/
namespace FourColor.SixContactCycle

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ContactSelection FiveSixCoverage FiveRimSaturation
noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rot : Data G) (sph : SphericalSixStarSupply.Sphere G rot)
  (deg : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  {S : Finset V} (cl : Cluster G S) (stuck : Stuck G S) (size : S.card = 6)
  (filled : Filled G)

omit [Fintype V] [DecidableEq V] in
theorem pentagon {a b c d e : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (de : G.Adj d e) (ea : G.Adj e a)
    (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) (da : d ≠ a) (eb : e ≠ b)
    (nac : ¬ G.Adj a c) (nbd : ¬ G.Adj b d) (nce : ¬ G.Adj c e)
    (nda : ¬ G.Adj d a) (neb : ¬ G.Adj e b) :
    ∃ C : cycleGraph 5 ↪g G, ∀ i, C i = ![a,b,c,d,e] i := by
  let f : Fin 5 → V := ![a,b,c,d,e]
  have inj : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f,ab.ne,bc.ne,cd.ne,de.ne,ea.ne,ac,bd,ce,da,eb,
        ab.ne.symm,bc.ne.symm,cd.ne.symm,de.ne.symm,ea.ne.symm,
        ac.symm,bd.symm,ce.symm,da.symm,eb.symm]
  have edges (i j : Fin 5) : G.Adj (f i) (f j) ↔ (cycleGraph 5).Adj i j := by
    have rev {x y : V} (h : ¬ G.Adj x y) : ¬ G.Adj y x := fun e => h e.symm
    fin_cases i <;> fin_cases j <;>
      simp [f,cycleGraph_adj,ab,bc,cd,de,ea,ab.symm,bc.symm,cd.symm,de.symm,ea.symm,
        nac,nbd,nce,nda,neb,rev nac,rev nbd,rev nce,rev nda,rev neb,
        show (-2 : Fin 5) ≠ 1 by decide,show (-3 : Fin 5) ≠ 1 by decide,
        show (-4 : Fin 5) = 1 by decide]
  exact ⟨⟨⟨f,inj⟩,fun {_ _} => edges _ _⟩, fun _ => rfl⟩

include sph deg cl stuck size filled in
theorem no_five (C : cycleGraph 5 ↪g G) (inside : ∀ i, C i ∈ S) : False := by
  obtain ⟨p,hp,all⟩ := filled C
  have sub : Finset.univ.image C ⊆ contacts G S p := by
    intro x h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨inside i,all i⟩
  have lower := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ C.injective,Finset.card_univ,Fintype.card_fin] at lower
  have miss : ∃ y ∈ S, ¬ G.Adj p y := by
    by_contra! h
    have le := Finset.card_le_card (show S ⊆ G.neighborFinset p from
      fun x hx => (SimpleGraph.mem_neighborFinset _ _ _).mpr (h x hx))
    rw [SimpleGraph.card_neighborFinset_eq_degree,hp] at le
    omega
  obtain ⟨y,hy,gap⟩ := miss
  have ne : p ≠ y := by rintro rfl; have := cl.six p hy; omega
  obtain ⟨z,hz,zy,_,other⟩ := second_gap rot sph deg cl stuck hy ne gap
  have le := Finset.card_le_card (show insert z (insert y (contacts G S p)) ⊆ S from
    Finset.insert_subset hz (Finset.insert_subset hy (Finset.filter_subset _ _)))
  rw [Finset.card_insert_of_notMem (by simp [contacts,zy,other]),
      Finset.card_insert_of_notMem (by simp [contacts,gap])] at le
  omega

include sph deg cl stuck in
theorem extend_gap {x y : V} (hy : y ∈ S) (ne : x ≠ y) (gap : ¬ G.Adj x y) :
    ∃ z ∈ S, G.Adj y z ∧ x ≠ z ∧ ¬ G.Adj x z := by
  obtain ⟨a,b,ya,yb,sa,sb,ab,missing⟩ := stuck y hy
  by_cases xa : G.Adj x a
  · have xb : ¬ G.Adj x b := fun e => (NativeFourCycleChord.four_cycle_chord
      rot sph deg xa ya.symm yb e.symm ne ab).elim gap missing
    exact ⟨b,cl.closed y hy b yb sb,yb,fun eq => gap (eq.symm ▸ yb.symm),xb⟩
  exact ⟨a,cl.closed y hy a ya sa,ya,fun eq => gap (eq.symm ▸ ya.symm),xa⟩

include sph deg cl stuck in
private theorem flank {x y z : V} (hy : y ∈ S) (xy : x ≠ y) (gap : ¬ G.Adj x y)
    (only : ∀ a ∈ S, G.Adj y a → a ≠ z → G.Adj x a) :
    ∃ a ∈ S, G.Adj x a ∧ G.Adj y a ∧ a ≠ z ∧ ¬ G.Adj a z := by
  obtain ⟨a,b,ya,yb,sa,sb,ab,miss⟩ := stuck y hy
  have ha := cl.closed y hy a ya sa
  have hb := cl.closed y hy b yb sb
  by_cases az : a = z
  · subst z
    exact ⟨b,hb,only b hb yb ab.symm,yb,ab.symm,fun h => miss h.symm⟩
  have xa := only a ha ya az
  by_cases bz : b = z
  · subst z
    exact ⟨a,ha,xa,ya,ab,miss⟩
  exact ((NativeFourCycleChord.four_cycle_chord rot sph deg xa ya.symm yb
    (only b hb yb bz).symm xy ab).elim gap miss).elim

include sph deg cl stuck size filled in
theorem two_of_gap {x y : V} (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y)
    (gap : ¬ G.Adj x y) : (contacts G S x).card ≤ 2 := by
  obtain ⟨z,hz,yz,xz,other⟩ := extend_gap rot sph deg cl stuck hy ne gap
  by_contra! three
  have sub : insert x (insert y (insert z (contacts G S x))) ⊆ S :=
    Finset.insert_subset hx (Finset.insert_subset hy (Finset.insert_subset hz
      (Finset.filter_subset _ _)))
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_insert_of_notMem (by simp [contacts,ne,xz]),
        Finset.card_insert_of_notMem (by simp [contacts,yz.ne,gap]),
        Finset.card_insert_of_notMem (by simp [contacts,other])]
    omega)
  have rest (t : V) (ht : t ∈ S) (a : x ≠ t) (b : y ≠ t) (c : z ≠ t) : G.Adj x t := by
    rw [← eq] at ht
    simp only [Finset.mem_insert,a.symm,b.symm,c.symm,false_or] at ht
    exact (Finset.mem_filter.mp ht).2
  obtain ⟨a,ha,xa,ya,az,naz⟩ := flank rot sph deg cl stuck hy ne gap
    (fun t ht yt tz => rest t ht (fun h => gap (h.symm ▸ yt.symm)) yt.ne tz.symm)
  obtain ⟨b,hb,xb,zb,by',nby⟩ := flank rot sph deg cl stuck hz xz other
    (fun t ht zt ty => rest t ht (fun h => other (h.symm ▸ zt.symm)) ty.symm zt.ne)
  have ab : a ≠ b := by rintro rfl; exact naz zb.symm
  have nab : ¬ G.Adj a b := fun e => (NativeFourCycleChord.four_cycle_chord
    rot sph deg ya e zb.symm yz.symm by'.symm az).elim (fun h => nby h.symm) naz
  obtain ⟨C,labels⟩ := pentagon xa ya.symm yz zb xb.symm ne az by'.symm xz.symm
    ab.symm gap naz (fun h => nby h.symm) (fun h => other h.symm) (fun h => nab h.symm)
  apply no_five rot sph deg cl stuck size filled C
  intro i
  rw [labels]
  fin_cases i <;> first | exact hx | exact ha | exact hy | exact hz | exact hb

include sph deg cl stuck size filled in
theorem two {x : V} (hx : x ∈ S) :
    (contacts G S x).card ≤ 2 := by
  by_cases all : ∀ y ∈ S, x ≠ y → G.Adj x y
  · obtain ⟨y,z,xy,xz,sy,sz,yz,miss⟩ := stuck x hx
    have hy := cl.closed x hx y xy sy
    have bound := two_of_gap rot sph deg cl stuck size filled hy (cl.closed x hx z xz sz) yz miss
    obtain ⟨a,b,ya,yb,sa,sb,ab,no⟩ := stuck y hy
    have ha := cl.closed y hy a ya sa
    have hb := cl.closed y hy b yb sb
    have xa : x ≠ a := by rintro rfl; exact no (all b hb ab)
    have xb : x ≠ b := by rintro rfl; exact no (all a ha ab.symm).symm
    have sub : ({x,a,b} : Finset V) ⊆ contacts G S y := by
      simp [Finset.insert_subset_iff,contacts,hx,ha,hb,xy.symm,ya,yb]
    have three := Finset.card_le_card sub
    simp [ab,xa,xb] at three
    omega
  · push Not at all
    obtain ⟨y,hy,ne,gap⟩ := all
    have := two_of_gap rot sph deg cl stuck size filled hx hy ne gap
    omega

include sph deg cl stuck size filled in
theorem pair {x y : V} (hx : x ∈ S) (hy : y ∈ S) (xy : G.Adj x y) :
    ∃ z ∈ S, G.Adj x z ∧ y ≠ z ∧ ¬ G.Adj y z ∧
      ∀ t ∈ S, G.Adj x t → t = y ∨ t = z := by
  obtain ⟨a,b,xa,xb,sa,sb,ab,gap⟩ := stuck x hx
  have ha := cl.closed x hx a xa sa
  have hb := cl.closed x hx b xb sb
  have sub : ({a,b} : Finset V) ⊆ contacts G S x := by
    simp [Finset.insert_subset_iff,contacts,ha,hb,xa,xb]
  have eq := Finset.eq_of_subset_of_card_le sub
    (by simpa [ab] using two rot sph deg cl stuck size filled hx)
  have cover (t : V) (ht : t ∈ S) (xt : G.Adj x t) : t = a ∨ t = b := by
    have mem : t ∈ contacts G S x := Finset.mem_filter.mpr ⟨ht,xt⟩
    rwa [← eq, Finset.mem_insert, Finset.mem_singleton] at mem
  rcases cover y hy xy with rfl | rfl
  · exact ⟨b,hb,xb,ab,gap,cover⟩
  · exact ⟨a,ha,xa,ab.symm,fun e => gap e.symm,fun t ht e => (cover t ht e).symm⟩

structure Row (H : SimpleGraph V) [DecidableRel H.Adj] where
  c : Fin 6 → V
  inj : Function.Injective c
  six : ∀ i, H.degree (c i) = 6
  step : ∀ i, H.Adj (c i) (c (i+1))
  only : ∀ i v, H.Adj (c i) v → H.degree v = 6 → v = c (i-1) ∨ v = c (i+1)

include sph deg cl stuck size filled in
theorem ring : Nonempty (Row G) := by
  obtain ⟨x,hx⟩ := cl.live
  obtain ⟨y,z,xy,xz,sy,sz,yz,gap⟩ := stuck x hx
  have hy := cl.closed x hx y xy sy
  have hz := cl.closed x hx z xz sz
  have p {x y : V} := @pair V _ _ G rot sph deg S cl stuck size filled x y
  obtain ⟨a,ha,ya,xa,noXA,cy⟩ := p hy hx xy.symm
  obtain ⟨b,hb,zb,xb,noXB,cz⟩ := p hz hx xz.symm
  have az : ¬ G.Adj a z := fun e => (NativeFourCycleChord.four_cycle_chord
    rot sph deg xy ya e xz.symm xa yz).elim noXA gap
  have ab : a ≠ b := by rintro rfl; exact az zb.symm
  have za : z ≠ a := by rintro rfl; exact gap ya
  have yb : y ≠ b := by rintro rfl; exact gap zb.symm
  have noYB : ¬ G.Adj y b := fun e => (cy b hb e).elim xb.symm ab.symm
  have noAB : ¬ G.Adj a b := by
    intro edge
    obtain ⟨C,h⟩ := pentagon xy ya edge zb.symm xz.symm xa yb za.symm xb.symm yz.symm
      noXA noYB az (fun e => noXB e.symm) (fun e => gap e.symm)
    apply no_five rot sph deg cl stuck size filled C
    intro i
    rw [h]
    fin_cases i <;> first | exact hx | exact hy | exact ha | exact hb | exact hz
  obtain ⟨t,ht,at',yt,_,_⟩ := p ha hy ya.symm
  have xt : x ≠ t := fun e => noXA (e.symm ▸ at'.symm)
  have zt : z ≠ t := fun e => az (e.symm ▸ at')
  have tb : t ≠ b := fun e => noAB (e ▸ at')
  have eq : ({x,y,a,t,b,z} : Finset V) = S := by
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff,hx,hy,hz,ha,hb,ht]
    · simp [size,xy.ne,xa,xt,xb,xz.ne,ya.ne,yt,yb,yz,at'.ne,ab,za.symm,tb,zt.symm,zb.ne.symm]
  obtain ⟨u,hu,bu,zu,_,_⟩ := p hb hz zb.symm
  have bt : G.Adj b t := by
    rw [← eq] at hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with h|h|h|h|h|h <;> subst u
    · exact (noXB bu.symm).elim
    · exact (noYB bu.symm).elim
    · exact (noAB bu.symm).elim
    · exact bu
    · exact (bu.ne rfl).elim
    · contradiction
  let c : Fin 6 → V := ![x,y,a,t,b,z]
  have inj : Function.Injective c := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [c,xy.ne,xa,xt,xb,xz.ne,ya.ne,yt,yb,yz,at'.ne,ab,za.symm,tb,zt.symm,zb.ne.symm,
        xy.ne.symm,xa.symm,xt.symm,xb.symm,xz.ne.symm,ya.ne.symm,yt.symm,yb.symm,yz.symm,
        at'.ne.symm,ab.symm,za,tb.symm,zt,zb.ne]
  have st : ∀ i, G.Adj (c i) (c (i+1)) := by
    intro i
    fin_cases i <;> first | exact xy | exact ya | exact at' | exact bt.symm | exact zb.symm
                          | exact xz.symm
  have inside : ∀ i, c i ∈ S := by
    intro i
    fin_cases i <;> first | exact hx | exact hy | exact ha | exact ht | exact hb | exact hz
  refine ⟨c,inj,fun i => cl.six _ (inside i),st,?_⟩
  intro i v e six
  have back : G.Adj (c i) (c (i-1)) := by simpa using (st (i-1)).symm
  obtain ⟨w,_,_,nw,_,cover⟩ := p (inside i) (inside (i-1)) back
  have diff : c (i+1) ≠ c (i-1) := inj.ne (by fin_cases i <;> decide)
  have right := (cover _ (inside (i+1)) (st i)).resolve_left diff
  rw [right]
  exact cover _ (cl.closed _ (inside i) _ e six) e

end
end FourColor.SixContactCycle
