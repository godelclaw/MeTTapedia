import MettapediaFourColor.LocalSiteCut

/-!
# Parity and sharp size alternative for the marks

The crossing edges are a matching, so count them on just one shore.
All other vertices of that shore are internally paired. In the case
of five crossings, internal six-connectivity leaves only five vertices
on at least one shore.
-/
namespace FourColor.Augment.Local.Belt
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24CyclicThreeCutConnectedSides
open GoertzelV24SimpleGraphTaitBridge
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G F H : SimpleGraph V} {x y : V}

theorem count_marks (p : Partner G F H x y) (stop : ¬shore G F x y) :
    (size (marks G F) : F2) = 1 := by
  let S := shore G F x
  choose t hit using p.first.hit
  let A := fun i => S i ∧ ¬S (t i)
  let B := fun i => S i ∧ S (t i)
  have flip (i) : t (t i) = i := p.first.unique (hit _) (hit i).symm
  have zero : weight B = 0 := by
    apply weight_pair p.first.toPairingChange
    exact fun i h => ⟨_,hit i,h.2,by rw [flip]; exact h.1⟩
  have part : weight A + weight B = weight S := by
    simp only [weight,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : S (t i) <;> simp [A,B,h]
  have n : (Finset.univ.filter A).card = size (marks G F) := by
    unfold size
    apply Finset.card_bij (fun i _ => s(i,t i))
    · intro i h
      obtain ⟨hi,hj⟩ := (Finset.mem_filter.mp h).2
      exact mem_edgeFinset.mpr ((cut p stop (p.first.sub (hit i))).mpr
        (fun q => hj (q.mp hi)))
    · intro i a j b eq
      rcases Sym2.eq_iff.mp eq with h|h
      · exact h.1
      exact ((Finset.mem_filter.mp b).2.2 (h.1 ▸ (Finset.mem_filter.mp a).2.1)).elim
    rintro ⟨i,j⟩ e
    have m : Site G F i j := mem_edgeFinset.mp e
    have q := m.choose_spec
    have diff := (cut p stop q.edge).mp m
    have f : t i = j := p.first.unique (hit i) q.mark.1
    have k : t j = i := p.first.unique (hit j) q.mark.1.symm
    by_cases h : S i
    · refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,?_⟩,by rw [f]⟩
      rw [f]; exact fun b => diff (iff_of_true h b)
    refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩,by rw [k,Sym2.eq_swap]⟩
    · exact Classical.byContradiction fun b => diff (iff_of_false h b)
    rwa [k]
  rw [zero,add_zero] at part
  have h := part.trans (odd p stop).1
  rw [← n]
  simp only [weight,Finset.sum_const,nsmul_one] at h
  convert h using 4

variable [DecidableRel G.Adj]

theorem cycle (g : Geometry G) (f : Full G F)
    {S : V → Prop} (mem : S x)
    (closed : ∀ i j, S i → (G \ F).Adj i j → S j) :
    HasCycleOnSide G S := by
  classical
  let T := {v | inducedReachableSide G S x mem v}
  have close {v : T} {j} (a : (G \ F).Adj v.val j) : j ∈ T := by
    obtain ⟨h,r⟩ := v.property
    have m := closed _ _ h a
    exact ⟨m,r.trans (Adj.reachable (G := G.induce {w | S w}) a.1)⟩
  let K := G.induce T
  have low (v : T) : 2 ≤ K.degree v := by
    obtain ⟨i,j,n,t⟩ := Finset.card_eq_two.mp
      (((G \ F).card_neighborFinset_eq_degree v.val).trans
        ((degree_instance_independent _ _ _).trans (f.two g v.val)))
    have a : (G \ F).Adj v.val i := by rw [← mem_neighborFinset,t]; simp
    have b : (G \ F).Adj v.val j := by rw [← mem_neighborFinset,t]; simp
    let l : T := ⟨i,close (v := v) a⟩
    let r : T := ⟨j,close (v := v) b⟩
    have d : l ≠ r := fun e => n (congrArg Subtype.val e)
    have sub : ({l,r} : Finset T) ⊆ K.neighborFinset v := by
      intro u h
      rw [mem_neighborFinset]
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl
      · exact a.1
      exact b.1
    simpa [d] using Finset.card_le_card sub
  by_contra no
  have ac : K.IsAcyclic := by
    intro v w h
    let inc := (SimpleGraph.Embedding.induce (G := G) T).toHom
    apply no
    refine ⟨_,v.property.choose,w.map inc,h.map (fun _ _ e => Subtype.ext e),?_⟩
    intro u z
    rw [Walk.support_map] at z
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp z
    exact a.property.choose
  have tree : K.IsTree :=
    ⟨RootedCutSaturation.induce_inducedReachableSide_connected (G := G) S x mem,ac⟩
  have limit : K.edgeFinset.card + 1 = Fintype.card T := tree.card_edgeFinset
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun i _ => low i)
  have total : ∑ i, K.degree i = 2*K.edgeFinset.card := by
    refine Eq.trans ?_ K.sum_degrees_eq_twice_card_edges
    exact Finset.sum_congr rfl fun i _ => SimpleGraph.degree_instance_independent i _ _
  rw [total,Finset.sum_const,Finset.card_univ,smul_eq_mul] at bound
  omega

theorem exact_cut (g : Geometry G)
    (p : Partner G F H x y) (stop : ¬shore G F x y) :
    ∃ c : ExactSizedCyclicEdgeCut G (size (marks G F)),
      c.side = shore G F x ∧ ∀ e, e ∈ c.edgeCut ↔ e.val ∈ (marks G F).edgeSet := by
  classical
  let S := shore G F x
  let E := Finset.univ.filter (fun e : G.edgeSet => e.val ∈ (marks G F).edgeSet)
  have bd (e : G.edgeSet) : e ∈ E ↔ e.val ∈ (marks G F).edgeSet := by simp [E]
  have edges (e : G.edgeSet) : e ∈ E ↔ EdgeCrossesVertexSide G S e := by
    rw [bd]
    constructor
    · rcases e with ⟨⟨a,b⟩,h⟩
      intro t
      have m : Site G F a b := t
      have n : ¬(S a ↔ S b) := (cut p stop m.choose_spec.edge).mp m
      by_cases l : S a
      · exact ⟨a,b,Sym2.mem_mk_left _ _,Sym2.mem_mk_right _ _,l,fun k => n (iff_of_true l k)⟩
      exact ⟨b,a,Sym2.mem_mk_right _ _,Sym2.mem_mk_left _ _,
        Classical.byContradiction fun k => n (iff_of_false l k),l⟩
    rintro ⟨a,b,m,n,s,z⟩
    have r := sym2_eq_mk_of_mem_of_mem_of_ne m n (fun k => z (k ▸ s))
    have edge : G.Adj a b := (mem_edgeSet _).mp (r ▸ e.2)
    rw [r]
    exact (cut p stop edge).mpr fun h => z (h.mp s)
  have eq : E.card = size (marks G F) := by
    unfold size
    refine Finset.card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · exact fun i h => mem_edgeFinset.mpr ((bd i).mp h)
    rintro ⟨a,b⟩ h
    have w : Site G F a b := mem_edgeFinset.mp h
    exact ⟨⟨s(a,b),w.choose_spec.edge⟩,(bd _).mpr w,rfl⟩
  have inside := cycle g p.first (show S x from .refl _)
    (fun _ _ a t => a.trans (keep t).reachable)
  have outside := cycle g p.first (S := fun i => ¬S i) (x := y) stop
    (fun _ _ n t a => n (a.trans (keep t).symm.reachable))
  exact ⟨⟨E,S,edges,eq,inside,outside⟩,rfl,bd⟩

theorem alternatives (g : Geometry G) (internal : CubicDualInternallySixConnected G)
    (p : Partner G F H x y) (stop : ¬shore G F x y) :
    7 ≤ size (marks G F) ∨ (size (marks G F) = 5 ∧
      ((Finset.univ.filter (shore G F x)).card ≤ 5 ∨
       (Finset.univ.filter (fun i => ¬shore G F x i)).card ≤ 5)) := by
  classical
  by_cases big : 7 ≤ size (marks G F)
  · exact .inl big
  have low := five g internal.1 p stop
  have ne : size (marks G F) ≠ 6 := by
    intro e
    have t := count_marks p stop
    rw [e] at t
    exact (by decide +kernel : ((6:ℕ) : F2) ≠ 1) t
  have eq : size (marks G F) = 5 := by omega
  obtain ⟨c,side,_⟩ := exact_cut g p stop
  let b : ExactSizedCyclicEdgeCut G 5 :=
    ⟨c.edgeCut,c.side,c.hcut_eq,c.hcard_eq.trans eq,c.hinside_cycle,c.houtside_cycle⟩
  have small := internal.2 b
  have a : exactCutVertexSide b = Finset.univ.filter (shore G F x) := by
    ext i
    simp only [mem_exactCutVertexSide_iff,Finset.mem_filter,Finset.mem_univ,true_and]
    exact Iff.of_eq (congrFun side i)
  have d : exactCutVertexSide b.compl = Finset.univ.filter (fun i => ¬shore G F x i) := by
    ext i
    simp only [mem_exactCutVertexSide_iff,Finset.mem_filter,Finset.mem_univ,true_and]
    exact not_congr (Iff.of_eq (congrFun side i))
  rw [a,d] at small
  exact .inr ⟨eq,small⟩

end
end FourColor.Augment.Local.Belt
