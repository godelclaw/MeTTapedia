import Mettapedia.Combinatorics.WitnessRigidity.SkipSparseCount

/-!
# Private live sets and the independent set left unread
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipSparse
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {A K T V W : Finset I} {p : I × I} {i j : I} {k : ℕ}
variable [Fintype I]
variable [Nonempty I]
variable {D : B → Finset I} {a c : B}
variable [Fintype B]
variable {x : Bits I} {d : B → Block I} {side : I → Bool} {t : Bool}

def pool (G : I → I → Prop) (d : B → Block I) (x : Bits I) (a : B) :=
  univ.filter fun i => Private d a x i ∧ Live G x i

def spare (G : I → I → Prop) (d : B → Block I) (x : Bits I) :=
  univ.filter fun i => Skip d x i ∧ Live G x i

omit [Nonempty I] [Fintype B] in
theorem in_pool : i ∈ pool G d x a ↔ Private d a x i ∧ Live G x i := by
  simp [pool]

omit [Nonempty I] [Fintype B] in
theorem in_spare : i ∈ spare G d x ↔ Skip d x i ∧ Live G x i := by
  simp [spare]

omit [Nonempty I] [Fintype B] in
theorem pool_apart (G : I → I → Prop) (d : B → Block I) (x : Bits I) :
    Apart (pool G d x) (spare G d x) where
  disjoint _ := disjoint_left.mpr fun _ hi hj =>
    (in_spare.mp hj).1 _ (in_pool.mp hi).1.1
  unique _ _ _ hi hj := ((in_pool.mp hi).1.2 _ (in_pool.mp hj).1.1).symm

omit [Nonempty I] [Fintype B] in
theorem pool_cap (ha : ((d a).reads x).card ≤ k) :
    (pool G d x a).card ≤ k :=
  (card_le_card (show pool G d x a ⊆ (d a).reads x from fun _ hi =>
    (in_pool.mp hi).1.1)).trans ha

omit [Nonempty I] [Fintype B] [Fintype I] in
theorem no_skip_edge (hg : Correct G d) (hx : Pass d x) (hi : Skip d x i)
    (hj : Skip d x j) : ¬ G i j := by
  intro he
  have hh : Pass d (turnOn x i j) := by
    intro a
    refine (d a).pass x _ (fun k hk => ?_) (hx a)
    have hu : k ≠ i := fun h => hi a (h ▸ hk)
    have hv : k ≠ j := fun h => hj a (h ▸ hk)
    simp [turnOn,hu,hv]
  exact hg _ hh he (by simp [turnOn]) (by simp [turnOn])

def Half (G : I → I → Prop) :=
  ∀ K : Finset I, (∀ i ∈ K, ∀ j ∈ K, ¬ G i j) → 2 * K.card ≤ Fintype.card I

omit [Nonempty I] [Fintype B] in
theorem spare_half (hh : Half G) (hg : Correct G d) (hx : Pass d x) :
    2 * (spare G d x).card ≤ Fintype.card I :=
  hh _ fun _ hi _ hj => no_skip_edge hg hx (in_spare.mp hi).1 (in_spare.mp hj).1

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipSparse
