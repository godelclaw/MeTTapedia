import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalSix
import Mathlib.Data.Nat.Choose.Sum

/-!
# Boolean inversion and the cost of truncating observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
open Finset LocalDistribution
open scoped Classical

variable {V A M : Type*} [Fintype V] [DecidableEq V] [Fintype A] [AddCommGroup M]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → M}

noncomputable section

variable {F : Visible V} {p q : Data V A M}
variable {H : Visible V} {u v : (V → A) → M} {e : V → A}

theorem cancel (s t : Finset V) :
    (∑ u ∈ (univ \ s).powerset, if s ∪ u ⊆ t then (-1 : ℤ) ^ u.card else 0) =
      if s = t then 1 else 0 := by
  by_cases h : s ⊆ t
  · have he : (univ \ s).powerset.filter (fun u => s ∪ u ⊆ t) = (t \ s).powerset := by
      ext u
      rw [mem_filter,mem_powerset,mem_powerset,union_subset_iff]
      constructor
      · rintro ⟨hl,_,hr⟩ x hx
        exact mem_sdiff.mpr ⟨hr hx,(mem_sdiff.mp (hl hx)).2⟩
      · intro hu
        exact ⟨Subset.trans hu (sdiff_subset_sdiff (subset_univ t) Subset.rfl),
          h,Subset.trans hu sdiff_subset⟩
    have hh : t \ s = ∅ ↔ s = t := by
      rw [sdiff_eq_empty_iff_subset]
      exact ⟨Subset.antisymm h,fun e => e ▸ Subset.rfl⟩
    rw [← sum_filter,he,sum_powerset_neg_one_pow_card]
    simp only [hh]
  · have he (u : Finset V) : ¬ s ∪ u ⊆ t := fun hs => h (union_subset_iff.mp hs).1
    have ne : s ≠ t := fun e => h (e ▸ Subset.rfl)
    simp [he,ne]

theorem inversion (f : Finset V → ℤ) (s : Finset V) :
    (∑ u ∈ (univ \ s).powerset, (-1 : ℤ) ^ u.card *
      ∑ t ∈ supersets (s ∪ u), f t) = f s := by
  simp only [supersets,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  have he (t : Finset V) :
      (∑ u ∈ (univ \ s).powerset, if s ∪ u ⊆ t then (-1 : ℤ) ^ u.card * f t else 0) =
        if s = t then f t else 0 := by
    simpa only [sum_mul,ite_mul,zero_mul,one_mul] using congrArg (· * f t) (cancel s t)
  simp only [he,sum_ite_eq,mem_univ,ite_true]

theorem mobius (F : Visible V) (s : Finset V) :
    coefficient F s = ∑ u ∈ (univ \ s).powerset,
      if F (s ∪ u) then (-1 : ℤ) ^ u.card else 0 := by
  simpa only [upper_sum,mul_ite,mul_one,mul_zero] using (inversion (coefficient F) s).symm

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
