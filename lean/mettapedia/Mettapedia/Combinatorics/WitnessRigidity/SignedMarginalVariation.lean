import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalReset

/-!
# Exact worst-case variation of the sparse projection
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
open Finset LocalDistribution
open scoped Classical

variable {V A M : Type*} [Fintype V] [DecidableEq V] [Fintype A] [AddCommGroup M]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → M}

noncomputable section

variable {F : Visible V} {p q : Data V A M}
variable {H : Visible V} {u v : (V → A) → M} {e : V → A}

def variation (w : (V → A) → ℤ) := ∑ a, |w a|

def price (F : Visible V) := ∑ s, |coefficient F s|

theorem contract (d : V → A) (s : Finset V) (w : (V → A) → ℤ) :
    variation (restrict d s w) ≤ variation w := by
  unfold variation restrict
  rw [← sum_fiberwise univ (fun a => reset d a s) (fun a => |w a|)]
  exact sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _

theorem upper (d : V → A) (F : Visible V) (w : (V → A) → ℤ) :
    variation (project d F w) ≤ price F * variation w := by
  rw [formula]
  unfold variation price
  simp only [Finset.sum_apply,sum_mul]
  apply le_trans (sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _))
  rw [sum_comm]
  apply sum_le_sum
  intro s _
  change (∑ a, |coefficient F s • restrict d s w a|) ≤ _
  simp_rw [zsmul_eq_mul,abs_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_left (contract d s w) (abs_nonneg _)

def atom (a b : V → A) : ℤ := if b = a then 1 else 0

theorem single (a : V → A) : variation (atom a) = 1 := by
  simp [variation,atom,apply_ite (fun x : ℤ => |x|)]

theorem restrict_atom (d a : V → A) (s : Finset V) :
    restrict d s (atom a) = atom (reset d a s) := by
  funext b
  simp only [restrict,atom,sum_ite_eq',mem_filter,mem_univ,true_and]
  simp only [eq_comm (a := b)]

omit [Fintype V] [Fintype A] in
theorem injective (h : ∀ i, a i ≠ d i) : Function.Injective (reset d a) := by
  intro s t e
  ext i
  have he := congrFun e i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [reset,hs,ht,h i,(h i).symm] at he ⊢

theorem coefficient_at (h : ∀ i, a i ≠ d i) (F : Visible V) (s : Finset V) :
    project d F (atom a) (reset d a s) = coefficient F s := by
  rw [formula,Finset.sum_apply,sum_eq_single s]
  · simp [restrict_atom,atom]
  · intro t _ ht
    have ne := mt (injective h).eq_iff.mp ht.symm
    simp [restrict_atom,atom,ne]
  · simp

theorem sharp (h : ∀ i, a i ≠ d i) (F : Visible V) :
    variation (project d F (atom a)) = price F := by
  apply le_antisymm
  · simpa only [single,mul_one] using upper d F (atom a)
  · unfold variation price
    have he := sum_le_sum_of_subset_of_nonneg
      (f := fun b => |project d F (atom a) b|) (subset_univ (univ.image (reset d a)))
      (fun _ _ _ => abs_nonneg _)
    rw [sum_image (injective h).injOn] at he
    simpa only [coefficient_at h] using he

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
