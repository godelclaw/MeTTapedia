import Mettapedia.Combinatorics.WitnessRigidity.BooleanSlicePacking
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Interval

/-!
# The Boolean subset transform exchanges two incidence functions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Coincident
open Finset MvPolynomial BooleanSlice
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {R : Type*} [CommRing R]

noncomputable section

variable {f g : Finset V → R} {n m : ℕ}

def zeta (f : Finset V → R) (s : Finset V) := ∑ t ∈ s.powerset, f t

def incidence (f : Finset V → R) (s t : Finset V) := if s ⊆ t then f s else 0

def pair (g : Finset V → Finset V → R) (u : Finset (V ⊕ V)) := g u.toLeft u.toRight

omit [DecidableEq V] [Fintype V] in
theorem split_sum (g : Finset V → Finset V → R) (u : Finset (V ⊕ V)) :
    zeta (pair g) u = ∑ s ∈ u.toLeft.powerset, ∑ t ∈ u.toRight.powerset, g s t := by
  let q (p : Finset V × Finset V) := g p.1 p.2
  rw [← sum_product _ _ q]
  unfold zeta
  refine sum_bij' (fun s _ => (s.toLeft,s.toRight)) (fun p _ => p.1.disjSum p.2) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    have hh := mem_powerset.mp hs
    refine mem_product.mpr ⟨mem_powerset.mpr ?_,mem_powerset.mpr ?_⟩
    · exact fun _ h => mem_toLeft.mpr (hh (mem_toLeft.mp h))
    exact fun _ h => mem_toRight.mpr (hh (mem_toRight.mp h))
  · intro p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    have hh := disjSum_mono (mem_powerset.mp h₁) (mem_powerset.mp h₂)
    rw [toLeft_disjSum_toRight] at hh
    exact mem_powerset.mpr hh
  · intro s _
    exact toLeft_disjSum_toRight
  · intro p _
    simp
  intro s _
  rfl

variable [CharP R 2]

omit [Fintype V] in
theorem cancel (f : Finset V → R) (s t : Finset V) :
    ∑ u ∈ t.powerset, incidence f s u = if t = s then f s else 0 := by
  simp only [incidence,← sum_filter,← Icc_eq_filter_powerset,sum_const,nsmul_eq_mul]
  by_cases hs : s ⊆ t
  · rw [card_Icc_finset hs,Nat.cast_pow,Nat.cast_ofNat]
    by_cases h : t = s
    · simp [h]
    have hh := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,Ne.symm h⟩)
    rw [show (2 : R) = 0 by simpa using CharP.cast_eq_zero R 2,
      zero_pow (by omega),zero_mul,ite_eq_right h]
  rw [Icc_eq_empty (show ¬ s ≤ t from hs),card_empty,Nat.cast_zero,zero_mul,
    ite_eq_right (by rintro rfl; exact hs Subset.rfl)]

omit [Fintype V] in
theorem transpose (f : Finset V → R) (s t : Finset V) :
    ∑ x ∈ s.powerset, ∑ y ∈ t.powerset, incidence f x y = incidence f t s := by
  simp only [cancel,sum_ite_eq,mem_powerset]
  rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.Coincident
