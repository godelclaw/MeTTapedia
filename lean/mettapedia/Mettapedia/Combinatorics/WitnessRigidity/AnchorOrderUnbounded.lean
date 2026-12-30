import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderFieldGap
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Unbounded simultaneous losses with the signs of all simple cycles fixed
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Pairing

variable {I H P K U V W X Y : Type*} {n a b : ℕ}

open Filter Topology

def Example (n : ℕ) (g : ℝ) :=
  ∃ (X : Type) (_ : Fintype X), Fintype.card X = n ∧ Gap X g

theorem fourth_power {d : ℕ} (hd : 0 < d) {g : ℝ} (hg : 0 ≤ g)
    (hs : 6*g*(6*d+1 : ℝ) < 2^d) :
    Example ((2^d)^4) g := by
  let F := GaloisField 2 d
  let _ : Fintype F := Fintype.ofFinite F
  have he : Fintype.card F = 2^d :=
    (Nat.card_eq_fintype_card (α := F)).symm.trans (GaloisField.card 2 d hd.ne')
  exact ⟨F × Plane.Pt F,inferInstance,by
    rw [Fintype.card_prod,Plane.points,he,pow_succ _ 3,mul_comm],Plane.gaps F he hg hs⟩

theorem unbounded (g : ℝ) (hg : 0 ≤ g) :
    ∀ᶠ d : ℕ in atTop, Example ((2^d)^4) g := by
  have hs : Tendsto (fun d : ℕ => 42*g * ((d:ℝ)^1 * (1/2)^d)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one 1 (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul (42*g)
  filter_upwards [eventually_gt_atTop 0,hs.eventually (gt_mem_nhds zero_lt_one)] with d hd h
  apply fourth_power hd hg
  rw [pow_one,div_pow,one_pow,mul_one_div,← mul_div_assoc,div_lt_one (by positivity)] at h
  have hh : (1:ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

end Pairing
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
