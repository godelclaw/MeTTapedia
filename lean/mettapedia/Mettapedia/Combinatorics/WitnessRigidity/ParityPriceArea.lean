import Mettapedia.Combinatorics.WitnessRigidity.MirrorPriceConflict

/-!
# Side counts and square sums for sixteen entries

Each affine bound is a discrete tangent to the squares at consecutive
integers. The same proof gives all necessary balancing bounds.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ParityPrice
open Finset MirrorPrice
open scoped Classical

variable {I X : Type*}

noncomputable section

structure Side where
  n : ℕ
  area : ℕ
  pos : 0 < n
  tangent : ∀ k : ℕ, (2*k+1)*16 ≤ area + k*(k+1)*n

theorem point (k x : ℕ) : (2*k+1)*x ≤ x^2+k*(k+1) := by
  rcases Nat.lt_or_ge k x with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ x by omega)
    ring_nf
    omega
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    ring_nf
    omega

def sideOf {K : Type*} (S : Finset K) (m : K → ℕ) (h : ∑ i ∈ S, m i = 16) : Side where
  n := S.card
  area := ∑ i ∈ S, (m i)^2
  pos := by
    by_contra! e
    have := card_eq_zero.mp (Nat.eq_zero_of_le_zero e)
    simp [this] at h
  tangent k := by
    have e := sum_le_sum (s := S) (fun i _ => point k (m i))
    rw [← mul_sum,h,sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm S.card] at e
    exact e

theorem Side.floor (s : Side) : 152 ≤ s.area + 22*s.n := by
  have := s.pos
  have := s.tangent 5
  have := s.tangent 3
  omega

theorem Side.small (s : Side) : (s.n = 1 → 256 ≤ s.area) ∧ (s.n = 2 → 128 ≤ s.area) ∧
    (s.n = 3 → 86 ≤ s.area) ∧ (s.n = 4 → 64 ≤ s.area) ∧
    (s.n = 5 → 52 ≤ s.area) ∧ (s.n = 6 → 44 ≤ s.area) := by
  have := s.tangent 15
  have := s.tangent 7
  have := s.tangent 5
  have := s.tangent 3
  have := s.tangent 2
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ParityPrice
