import Mettapedia.Combinatorics.WitnessRigidity.ServiceAllocation

/-!
# Every allocation with the canonical loads uses only equal prices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}
variable {r : X → ℚ} {w : Z → ℚ}
variable {P : X → Z → ℚ}

theorem Allocation.incoming (h : Allocation d s w P) (z : Z) :
    0 < w z ↔ ∃ x, 0 < P x z := by
  rw [← h.column]
  constructor
  · intro ht
    by_contra! hn
    exact ht.not_ge (sum_nonpos fun x _ => hn x)
  rintro ⟨x,hx⟩
  exact hx.trans_le (single_le_sum (f := fun i => P i z) (fun _ _ => h.nonneg _ _)
    (mem_univ x))

theorem Allocation.outgoing (h : Allocation d s w P) (x : X) :
    ∃ z, 0 < P x z := by
  by_contra! hn
  have he := sum_nonpos (s := univ) (fun z _ => hn z)
  rw [h.row] at he
  norm_num at he

theorem Allocation.active (h : Allocation d s w P) (hf : Profile d s r w)
    {x : X} {z : Z} (hx : 0 < P x z) : r x = w z := by
  have hl (i j) : P i j * r i ≤ P i j * w j := by
    rcases (h.nonneg i j).eq_or_lt with he|he
    · simp [← he]
    exact mul_le_mul_of_nonneg_left (hf.order _ _ (h.support i j he)) he.le
  have he : ∑ i, ∑ j, P i j * r i = ∑ i, ∑ j, P i j * w j := by
    conv =>
      lhs
      enter [2,i]
      rw [← sum_mul,h.row,one_mul]
    conv =>
      rhs
      rw [sum_comm]
      enter [2,j]
      rw [← sum_mul,h.column]
    exact hf.balance id
  have hr := (sum_eq_sum_iff_of_le (fun i (_ : i ∈ univ) =>
    sum_le_sum (fun j (_ : j ∈ univ) => hl i j))).mp he x (mem_univ _)
  have hc := (sum_eq_sum_iff_of_le (fun j (_ : j ∈ univ) => hl x j)).mp hr z (mem_univ _)
  exact mul_left_cancel₀ hx.ne' hc

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
