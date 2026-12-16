import Mettapedia.Combinatorics.WitnessRigidity.Stability
import Mettapedia.Combinatorics.WitnessRigidity.Ternary

/-!
# The first three support levels

The ratios to the minimum are measured by integer identities, without
dividing by powers of two in the coefficient field. Ternary equations
on four and six bits realize the two nontrivial endpoints.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
variable {f : Finset ι → K} {Y y : Finset ι} {m : ℕ}
variable {d : ℕ}

theorem scaled_second_gap {n d w : ℕ}
    (h : w = 0 ∨ w = 2^(n-d) ∨ 4*w = 5 * 2^(n-d) ∨ 21 * 2^(n-d) ≤ 16*w) :
    w = 0 ∨ 2^d * w = 2^n ∨ 4 * (2^d * w) = 5 * 2^n ∨ 21 * 2^n ≤ 16 * (2^d * w) := by
  by_cases hw : w = 0
  · exact Or.inl hw
  right
  rcases le_or_gt d n with hd|hd
  · have e : 2^d * 2^(n-d) = 2^n := by rw [← pow_add, Nat.add_sub_of_le hd]
    rcases h with hz|he|he|hl
    · contradiction
    · exact Or.inl (he.symm ▸ e)
    · right; left
      rw [mul_left_comm 4, he, mul_left_comm, e]
    · right; right
      calc
        _ = 2^d * (21 * 2^(n-d)) := by rw [mul_left_comm, e]
        _ ≤ 2^d * (16*w) := Nat.mul_le_mul_left _ hl
        _ = _ := mul_left_comm _ _ _
  · have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (show n+1 ≤ d from hd)
    rw [pow_succ] at h₁
    have h₂ : 2^d ≤ 2^d*w := Nat.le_mul_of_pos_right _ (by omega)
    omega

/-- Two consecutive gaps for polynomial support, over every field. -/
theorem DegreeLE.second_gap [DecidableEq K] (h : DegreeLE f d) :
    let n := Fintype.card ι
    let W := 2^d * weight f
    weight f = 0 ∨ W = 2^n ∨ 4*W = 5 * 2^n ∨ 21 * 2^n ≤ 16*W := by
  apply scaled_second_gap
  rw [← weight_twist f]
  exact (degree_iff.mp h).second_gap

theorem system_second_gap {J : Type*} [Fintype J] (a : J → ι → ZMod 3) (b : J → ZMod 3) :
    let w := (univ.filter fun x : Finset ι => ∀ j, (∑ i ∈ x, a j i) = b j).card
    let W := 4^Fintype.card J * w
    let n := Fintype.card ι
    w = 0 ∨ W = 2^n ∨ 4*W = 5 * 2^n ∨ 21 * 2^n ≤ 16*W := by
  have h := (system_degree a b).second_gap
  rw [system_weight, pow_mul, show (2:ℕ)^2 = 4 from rfl] at h
  exact h

/-- A single check on the Hamming weight. -/
def modCheck (n : ℕ) (b : ZMod 3) : Finset (Fin n) → ZMod 3 :=
  system (fun (_ : Unit) _ => 1) (fun _ => b)

theorem modCheck_degree (n : ℕ) (b : ZMod 3) : DegreeLE (modCheck n b) 2 := by
  simpa [modCheck] using system_degree (fun (_ : Unit) (_ : Fin n) => 1) (fun _ => b)

theorem modCheck_weight (n : ℕ) (b : ZMod 3) :
    weight (modCheck n b) = (univ.filter fun x : Finset (Fin n) => (x.card : ZMod 3) = b).card := by
  simp [modCheck, system_weight]

theorem second_attained : weight (modCheck 4 0) = 5 := (modCheck_weight 4 0).trans hit_four

theorem third_attained : weight (modCheck 6 1) = 21 := by
  rw [modCheck_weight]
  decide

end Mettapedia.Combinatorics.WitnessRigidity
