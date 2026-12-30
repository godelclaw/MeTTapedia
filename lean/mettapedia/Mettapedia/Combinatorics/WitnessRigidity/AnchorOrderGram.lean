import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderPenalty

/-!
# An orthogonality certificate using the sum of the two deviation costs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open Filter Topology SpokeFit PatternRate

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}


namespace Gram

variable {M Y : Type*} [Fintype M] {d : ℝ} {w : Y → M → ℝ} {o : M}

def dot (u v : M → ℝ) := ∑ m, u m * v m

theorem single (o : M) (S : Finset Y) (hd : ∀ y, dot (w y) (w y) = d)
    (hh : ∀ y ∈ S, ∀ z ∈ S, z ≠ y → dot (w y) (w z) = 0)
    {b : ℝ} (hb : ∀ y, w y o = b) (hp : 0 ≤ d) : b^2 * S.card ≤ d := by
  rcases S.eq_empty_or_nonempty with h|h
  · simpa [h] using hp
  have he : ∑ y ∈ S, ∑ z ∈ S, dot (w y) (w z) = (S.card:ℝ) * d := by
    have hl (y) (hy : y ∈ S) : (∑ z ∈ S, dot (w y) (w z)) = d := by
      rw [sum_eq_single_of_mem y hy (hh y hy),hd]
    rw [sum_congr rfl hl,sum_const,nsmul_eq_mul]
  have ha : ∑ m, (∑ y ∈ S, w y m)^2 = (S.card:ℝ) * d := by
    rw [← he]
    unfold dot
    simp_rw [show ∀ y, (∑ z ∈ S, ∑ m, w y m * w z m) =
        ∑ m, ∑ z ∈ S, w y m * w z m from fun _ => sum_comm]
    rw [sum_comm (s := S)]
    simp_rw [← mul_sum,← sum_mul,← sq]
  have hl := single_le_sum (f := fun m => (∑ y ∈ S, w y m)^2)
    (fun m _ => sq_nonneg _) (mem_univ o)
  rw [ha] at hl
  simp only [hb,sum_const,nsmul_eq_mul] at hl
  exact le_of_mul_le_mul_left (by nlinarith only [hl] :
    (S.card : ℝ) * (b^2*S.card) ≤ S.card*d) (by exact_mod_cast card_pos.mpr h)

def tensor (w : X → M → ℝ) (x : Fin n → X) (m : Fin n → M) :=
  ∏ i, w (x i) (m i)

theorem product (w : X → M → ℝ) (x y : Fin n → X) :
    dot (tensor w x) (tensor w y) = ∏ i, dot (w (x i)) (w (y i)) := by
  simp only [dot,tensor,Fintype.prod_sum,prod_mul_distrib]

theorem bound [Fintype X] {w : X → M → ℝ} {b : ℝ} (o : M)
    (hd : ∀ y, dot (w y) (w y) = d) (hb : ∀ y, w y o = b)
    (hp : 0 ≤ d) (hg : ∀ x y, 0 < c x y + c y x → dot (w x) (w y) = 0) (n : ℕ) :
    (b^2)^n * alpha (full X) c n ≤ d^n := by
  obtain ⟨S,hs,es⟩ := maximal (full X) c n
  have he (y : Fin n → X) : dot (tensor w y) (tensor w y) = d^n := by
    simp [product,hd]
  have hu (y : Fin n → X) : tensor w y (fun _ => o) = b^n := by simp [tensor,hb]
  rw [← es,← pow_mul,Nat.mul_comm,pow_mul]
  apply single _ S he _ hu (pow_nonneg hp _)
  intro x hx y hy hn
  rw [product]
  have hl := add_pos (hs.strict hx hy (fun _ => trivial) hn.symm)
    (hs.strict hy hx (fun _ => trivial) hn)
  rw [bill,bill,← sum_add_distrib] at hl
  by_contra hn
  exact hl.not_ge (sum_nonpos fun i hi => le_of_not_gt fun hu =>
    hn (prod_eq_zero hi (hg _ _ hu)))

end Gram
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
