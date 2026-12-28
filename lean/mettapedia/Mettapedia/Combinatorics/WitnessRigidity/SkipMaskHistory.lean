import Mettapedia.Combinatorics.WitnessRigidity.SkipMaskAverage

/-!
# Suppressing exactly the double readings in an induced matching
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipMask
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {x y z : Bits I} {i j : I} {U F : Finset I}
variable {b : Block I} {d : B → Block I} {a c : B} {w m : Bits I → ℝ} {P : Bits I → Prop}
variable {H K : Finset (I × I)} {p q : I × I} {O : Bits I → Finset I}
variable [Fintype I]
variable [Fintype B] {h r e : ℕ}
variable {ℓ : ℕ} {f : Mask (I × I)}

def Good (G : I → I → Prop) (H : Finset (I × I)) (d : B → Block I) (a c : B)
    (r ℓ : ℕ) (x : Bits I) :=
  Pass d x ∧ (clash H d a c x).card = r ∧
  2 * (lit G H d a c x).card + (960 * r + ℓ) ≤ (cuts G H d a c x).card

def Valid (G : I → I → Prop) (H : Finset (I × I)) (d : B → Block I) (a c : B)
    (r ℓ : ℕ) (x : Bits I) :=
  Pass d x ∧ clash H d a c x = ∅ ∧
  16 * (2 * (lit G H d a c x).card) + (960 * r + ℓ) ≤ 16 * (cuts G H d a c x).card

def choices (G : I → I → Prop) (H : Finset (I × I)) (d : B → Block I) (a c : B)
    (r ℓ : ℕ) (x : Bits I) :=
  useful (cuts G H d a c x) (lit G H d a c x) (clash H d a c x) (960 * r + ℓ)

omit [Fintype I] [Fintype B] in
theorem part_cuts (G : I → I → Prop) (H : Finset (I × I)) (d : B → Block I) (a c : B)
    (x : Bits I) (f : Mask (I × I)) :
    partOf (cuts G H d a c x) f 0 = cuts G (partOf H f 0) d a c x := by
  ext
  simp [cuts,partOf]
  tauto

omit [Fintype I] [Fintype B] in
theorem part_lit (G : I → I → Prop) (H : Finset (I × I)) (d : B → Block I) (a c : B)
    (x : Bits I) (f : Mask (I × I)) :
    partOf (lit G H d a c x) f 0 = lit G (partOf H f 0) d a c x := by
  ext
  simp [lit,cuts,partOf]
  tauto

theorem Good.valid (hg : Good G H d a c r ℓ x) (hf : f ∈ choices G H d a c r ℓ x) :
    Valid G (partOf H f 0) d a c r ℓ x := by
  obtain ⟨hu,hh⟩ := mem_filter.mp hf
  rw [Enough,part_cuts,part_lit] at hh
  refine ⟨hg.1,?_,hh⟩
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨hl,hr⟩ := mem_filter.mp hp
  obtain ⟨hm,he⟩ := mem_filter.mp hl
  exact (mem_filter.mp hu).2 p (mem_filter.mpr ⟨hm,hr⟩) he

theorem Good.abundant (hg : Good G H d a c r ℓ x) (hn : a ≠ c) :
    (Fintype.card (Mask (I × I)) : ℝ) ≤
      (16 * (16 / 15)^r) * (choices G H d a c r ℓ x).card := by
  have hh := enough_masks (cuts_disjoint hn)
    (show lit G H d a c x ⊆ cuts G H d a c x from filter_subset _ _) hg.2.2
  rw [hg.2.1] at hh
  convert hh using 1
  · congr 1
    congr 1
    exact Subsingleton.elim _ _
  · rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipMask
