import MettapediaFourColor.LocalExposure

/-!
# Where independent requests compete

Bipartite form of the Edmonds–Gallai decomposition. The least tight set
is exactly the set of vertices that can be exposed in some optimum.
All simultaneous exposure tests may be confined to that set. The proof
uses only the neighbourhood inequalities and works for disconnected
loose graphs, including the empty graph.
-/

namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {p : V → F2} {X S T D : Finset V}

theorem neat (src : S ⊆ loose G p) (_sub : T ⊆ loose G p) :
    neighbours G p (S \ neighbours G p T) ⊆ neighbours G p S \ T := by
  intro i h
  obtain ⟨k,j,l,e⟩ := Finset.mem_filter.mp h
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp l
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨k,j,a,e⟩,fun d =>
    b (Finset.mem_filter.mpr ⟨src a,i,d,e.symm⟩)⟩

theorem Core.independent (c : Core G p D) : Disjoint D (neighbours G p D) := by
  let A := neighbours G p D
  by_contra no
  have k : D \ A ⊂ D := ⟨Finset.sdiff_subset,fun s => no (Finset.disjoint_left.mpr
    fun _ e => (Finset.mem_sdiff.mp (s e)).2)⟩
  have t := (c.proper _ k).trans_le
    (Nat.add_le_add_right (Finset.card_le_card (neat (S := D) c.inside c.inside)) _)
  have a := Finset.card_sdiff_add_card_inter D A
  have b := Finset.card_sdiff_add_card_inter A D
  rw [Finset.inter_comm] at b
  have u := c.tight
  unfold A at *
  omega

def Requests (G : SimpleGraph V) (p : V → F2) (D X : Finset V) :=
  ∀ S ⊆ D \ X, S.card + X.card ≤ (neighbours G p S).card + deficit G p

theorem Core.must (c : Core G p D) (f : Together G p X) :
    X ⊆ D ∧ Requests G p D X := by
  have sub : X ⊆ loose G p := by
    obtain ⟨M,s,_,k⟩ := f
    exact fun x h => avail.mpr fun _ e => k x h _ (forced s e)
  have b := (exposure c.good sub).mp f
  have l := b (D \ X) (Finset.sdiff_subset_sdiff c.inside (Finset.Subset.refl _))
  have a := Finset.card_le_card ((Finset.sdiff_subset).trans
    (nsub (G := G) (p := p) (Finset.sdiff_subset (s := D) (t := X))) :
    (neighbours G p (D \ X) \ X) ⊆ neighbours G p D)
  have := c.tight
  constructor
  · have e := Finset.card_sdiff_add_card_inter D X
    exact (Finset.inter_eq_right.mp (Finset.eq_of_subset_of_card_le
      Finset.inter_subset_right (by omega)))
  exact fun S k => (b S (k.trans (Finset.sdiff_subset_sdiff c.inside
    (Finset.Subset.refl _)))).trans
      (Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _)

theorem Core.sufficient (c : Core G p D) (x : X ⊆ D) (r : Requests G p D X) :
    Together G p X := by
  refine (exposure c.good (x.trans c.inside)).mpr ?_
  intro S s
  let A := neighbours G p D
  let N := neighbours G p S
  let R := (S \ A) ∪ D
  have sl : S ⊆ loose G p := s.trans Finset.sdiff_subset
  have ct : D.card = A.card + deficit G p := c.tight
  have dis : Disjoint D A := c.independent
  have r1 : (S ∩ D).card + X.card ≤ ((N \ X) ∩ A).card + deficit G p := by
    have sub : S ∩ D ⊆ D \ X := fun i m => Finset.mem_sdiff.mpr
      ⟨(Finset.mem_inter.mp m).2,(Finset.mem_sdiff.mp (s (Finset.mem_inter.mp m).1)).2⟩
    have b : neighbours G p (S ∩ D) ⊆ (N \ X) ∩ A := by
      intro i h
      have z : i ∈ A := nsub Finset.inter_subset_right h
      exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
        ⟨nsub Finset.inter_subset_left h,fun v => Finset.disjoint_left.mp dis (x v) z⟩,z⟩
    exact (r _ sub).trans (Nat.add_le_add_right (Finset.card_le_card b) _)
  have r2 : (S ∩ A).card ≤ ((D \ X) ∩ N).card := by
    have b := r ((D \ X) \ N) Finset.sdiff_subset
    have k : neighbours G p ((D \ X) \ N) ⊆ A \ S :=
      (neat (Finset.sdiff_subset.trans c.inside) sl).trans
        (Finset.sdiff_subset_sdiff (nsub Finset.sdiff_subset) (Finset.Subset.refl _))
    have l := Finset.card_le_card k
    have a := Finset.card_sdiff_add_card_inter A S
    rw [Finset.inter_comm] at a
    have d := Finset.card_sdiff_of_subset x
    have e := Finset.card_sdiff_add_card_inter (D \ X) N
    have := Finset.card_le_card x
    omega
  have r3 : (neighbours G p R).card + ((D \ X) ∩ N).card ≤ A.card + ((N \ X) \ A).card := by
    have m : neighbours G p R ⊆ A ∪ (N \ D) := by
      intro i h
      have w := (Finset.mem_filter.mp h).1
      obtain ⟨j,e,h⟩ := (Finset.mem_filter.mp h).2
      rcases Finset.mem_union.mp e with l|l
      · exact Finset.mem_union.mpr (.inr (neat sl c.inside
          (Finset.mem_filter.mpr ⟨w,j,l,h⟩)))
      exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨w,j,l,h⟩))
    have k : Disjoint (neighbours G p R) ((D \ X) ∩ N) := by
      refine Finset.disjoint_left.mpr ?_
      intro i a b
      have u := (Finset.mem_sdiff.mp (Finset.mem_inter.mp b).1).1
      rcases Finset.mem_union.mp (m a) with e|e
      · exact Finset.disjoint_left.mp dis u e
      exact (Finset.mem_sdiff.mp e).2 u
    have v : neighbours G p R ∪ ((D \ X) ∩ N) ⊆ A ∪ ((N \ X) \ A) := by
      intro i h
      by_cases a : i ∈ A
      · exact Finset.mem_union.mpr (.inl a)
      refine Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨?_,a⟩))
      rcases Finset.mem_union.mp h with e|e
      · obtain ⟨n,d⟩ := Finset.mem_sdiff.mp ((Finset.mem_union.mp (m e)).resolve_left a)
        exact Finset.mem_sdiff.mpr ⟨n,fun u => d (x u)⟩
      obtain ⟨k,n⟩ := Finset.mem_inter.mp e
      exact Finset.mem_sdiff.mpr ⟨n,(Finset.mem_sdiff.mp k).2⟩
    rw [← Finset.card_union_of_disjoint k]
    exact (Finset.card_le_card v).trans (Finset.card_union_le _ _)
  have i : (S \ A) ∩ D = S ∩ D := by
    ext y
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,Finset.disjoint_left.mp dis h.2⟩,h.2⟩⟩
  have z := Finset.card_union_add_card_inter (S \ A) D
  rw [i] at z
  have k := hall c.good (S := R) (Finset.union_subset
    (Finset.sdiff_subset.trans sl) c.inside)
  have h := Finset.card_sdiff_add_card_inter S A
  have b := Finset.card_sdiff_add_card_inter (N \ X) A
  change _ ≤ (N \ X).card + _
  unfold R at *
  omega

theorem Core.exact (c : Core G p D) :
    Together G p X ↔ X ⊆ D ∧ Requests G p D X :=
  ⟨c.must,fun h => c.sufficient h.1 h.2⟩

theorem Core.single (c : Core G p D) (x : V) :
    Together G p {x} ↔ x ∈ D := by
  refine ⟨fun h => (c.must h).1 (Finset.mem_singleton_self _),fun h => ?_⟩
  apply c.sufficient (Finset.singleton_subset_iff.mpr h)
  intro S s
  have a := c.proper S ⟨s.trans Finset.sdiff_subset,
    fun k => (Finset.mem_sdiff.mp (s (k h))).2 (Finset.mem_singleton_self _)⟩
  rw [Finset.card_singleton]
  omega

end
end FourColor.Augment.Local
