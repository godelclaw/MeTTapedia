import Mettapedia.Combinatorics.WitnessRigidity.SkipEdgeSelection
import Mettapedia.Combinatorics.WitnessRigidity.PercentCornerLaw
import Mettapedia.Combinatorics.WitnessRigidity.PercentTilt

/-!
# Choosing empty private splits after a partial revelation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipEdge
open scoped Classical

noncomputable section

variable {I B : Type*} {G : I → I → Prop} {x y z : Bits I} {i j : I}
variable {H K T : Finset (I × I)} {p q : I × I} {m : Bits I → ℝ}
variable {d : B → Block I} {a c : B} [Fintype I] [Fintype B] {h r e f : ℕ}

omit [Fintype B] in
theorem bonds (hg : Induced G K) {b : ℝ} (hb : 0 < b)
    (hl : Law G (excluded K) z b m) (hc : ∀ p ∈ K, SkipEdge.Clean G z p) (p : K) :
    Isolated m (lhs K p) (rhs K p) (1/(b+1)) := by
  have he {i j : I} (hi : Incident p.val i) (hp : G i j) (hn : ¬ Incident p.val j) :
      j ∈ excluded K ∧ z j = false :=
    ⟨mem_filter.mpr ⟨mem_univ _,hg.ext p.property hi hp hn⟩,
      hc _ p.property _ _ hi hp hn⟩
  obtain ⟨hu,hv⟩ := endpoints p.property
  refine hl.bond hb hu hv ?_ ?_ (hg.arc _ p.property)
  · intro j hj hn
    apply he (Or.inl rfl) hj
    rintro (he'|he')
    · subst j; exact hl.loop _ hj
    · exact hn he'.symm
  · intro j hj hn
    apply he (Or.inr rfl) hj
    rintro (he'|he')
    · exact hn he'.symm
    · subst j; exact hl.loop _ hj

def tests (G : I → I → Prop) (H : Finset (I × I)) (d : B → Block I) (a c : B)
    (x : Bits I) := (cuts G H d a c x).filter fun p => x p.1 = false ∧ x p.2 = false

omit [Fintype I] [Fintype B] in
theorem unoccupied (hp : p ∈ tests G H d a c x) (ht : T ⊆ occupied K x) :
    p ∉ T := by
  obtain ⟨_,hl,hr⟩ := mem_filter.mp hp
  intro hh
  simpa [hl,hr] using (occupied_iff.mp (ht hh)).2

omit [Fintype B] in
theorem choose_private (hg : Induced G K) (hs : ∀ i j, G i j → G j i) (hn : a ≠ c)
    (ha : Agrees z x (excluded K)) (hk : tests G H d a c x ⊆ K)
    (hh : (tests G H d a c x).card = h) :
    ∃ u v : Fin h → I, Matching (residual (tested G d a c x) (excluded K)) (view I) (view I)
      (recordOf (d a) (excluded K) z x) (recordOf (d c) (excluded K) z x) u v ∧
      (∀ j, x (u j) = false ∧ x (v j) = false) ∧ ∀ j, Link (lhs K) (rhs K) (u j) (v j) := by
  let L := tests G H d a c x
  let f : Fin h ≃ L := (Fintype.equivFinOfCardEq ((Fintype.card_coe L).trans hh)).symm
  let g (j : Fin h) := (f j).val
  have ht (j) : g j ∈ tests G H d a c x := (f j).property
  have hin (j) : g j ∈ K := hk (ht j)
  have he (j) := induced_edge hg hs (hin j) d a x
  have hp (j) := order_ok hn (mem_filter.mp (mem_filter.mp (ht j)).1).2.1
  refine ⟨_,_,⟨hg.orient hin (Subtype.val_injective.comp f.injective) d a x,?_,?_,
    fun j => ⟨⟨(he j).1.1,.inr fun hc => hn ((hp j).1.2 c hc).symm,
      .inl fun ha => hn ((hp j).2.2 a ha)⟩,(he j).1.2⟩⟩,?_,fun j => (he j).2⟩
  · intro j
    rw [reads_id _ ha]
    exact mem_sdiff.mpr ⟨(hp j).1.1,(he j).1.2.1⟩
  · intro j
    rw [reads_id _ ha]
    exact mem_sdiff.mpr ⟨(hp j).2.1,(he j).1.2.2⟩
  · intro j
    have hu := (mem_filter.mp (ht j)).2
    rcases ordered d a x (g j) with hh|hh <;> rw [hh]
    · exact hu
    · exact hu.symm

omit [Fintype B] in
theorem choose_empty (hg : Induced G K) (hs : ∀ i j, G i j → G j i) (hn : a ≠ c)
    (ha : Agrees z x (excluded K)) (hk : tests G H d a c x ⊆ K)
    (hh : (tests G H d a c x).card = h) :
    ∃ u v : Fin h → I, Matching (residual G (excluded K)) (view I) (view I)
      (recordOf (d a) (excluded K) z x) (recordOf (d c) (excluded K) z x) u v ∧
      (∀ j, x (u j) = false ∧ x (v j) = false) ∧ ∀ j, Link (lhs K) (rhs K) (u j) (v j) := by
  obtain ⟨u,v,hh,he,ht⟩ := choose_private hg hs hn ha hk hh
  exact ⟨u,v,⟨hh.separate,hh.left,hh.right,fun j =>
    ⟨(hh.arcs j).1.1,(hh.arcs j).2⟩⟩,he,ht⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
