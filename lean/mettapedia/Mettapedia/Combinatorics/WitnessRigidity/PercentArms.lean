import Mettapedia.Combinatorics.WitnessRigidity.SkipTraceStar
import Mettapedia.Combinatorics.WitnessRigidity.PercentPrice

/-!
# Exact transcript costs on the free color class
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace
open scoped Classical

noncomputable section

variable {I B : Type*} {G : I → I → Prop} {x y z : Bits I} {i j : I}
variable {U F : Finset I} {d : B → Block I} {a c : B} {w m : Bits I → ℝ}
variable {side : I → Bool} {t : Bool} {O : Bits I → Finset I} {h r e f : ℕ}
variable [Fintype B] [Fintype I]

def intensity (F : Finset I) (z : Bits I) (i : I) := if i ∈ F then bit i z else (1:ℝ) / 180

omit [Fintype B] in
theorem Law.product (h : Law G F z 179 m) (hg : ∀ i, i ∉ F → Unblocked G F z i) :
    Independent m (intensity F z) := by
  intro i
  by_cases hi : i ∈ F
  · rw [intensity,ite_eq_left hi]
    exact fixed_fresh (fun _ hx => (h.support hx).2 _ hi)
  · rw [intensity,ite_eq_right hi]
    simpa only [show (179:ℝ) + 1 = 180 by norm_num] using h.fresh (by norm_num) hi
      (fun _ hx k hk => ((h.support hx).2 k (hg _ hi k hk).1).trans (hg _ hi k hk).2)

def idle (G : I → I → Prop) (side : I → Bool) (t : Bool) (x : Bits I) (S : Finset I) :=
  (S.filter fun i => Live G x i ∧ side i = t).card

def armCost (r e : ℕ) : ℝ := 180 ^ r * (180 / 179) ^ e

def armAt (G : I → I → Prop) (side : I → Bool) (t : Bool) (x : Bits I) (i : I) : ℝ :=
  (if x i = true ∧ side i = t then 180 else 1) *
    (if Live G x i ∧ side i = t then 180/179 else 1)

omit [Fintype B] in
theorem arm_point (hm : Law G (fixedSide G side t O z) z 179 m) (hx : m x ≠ 0)
    (hs : Across G side) (ho : Stable O) (i : I) :
    1 ≤ armAt G side t x i * matchProb (intensity (fixedSide G side t O z) z) x i := by
  by_cases hi : i ∈ fixedSide G side t O z
  · have hh : matchProb (intensity (fixedSide G side t O z) z) x i = 1 := by
      cases hu : z i <;> norm_num [matchProb,(hm.support hx).2 _ hi,intensity,bit,hu,hi]
    rw [hh,mul_one,armAt]
    split <;> split <;> norm_num
  · have he := fixed_stable hs t ho z x (hm.support hx).2
    have hu := free_iff.mp (show i ∉ fixedSide G side t O x by rwa [he])
    cases hh : x i <;> norm_num [armAt,matchProb,intensity,hi,hu.2.1,Live,hu.2.2,hh]

omit [Fintype B] in
theorem arm_price (hm : Law G (fixedSide G side t O z) z 179 m) (hx : m x ≠ 0)
    (hs : Across G side) (ho : Stable O) (S : Finset I) :
    1 ≤ armCost (onSide side t x S) (idle G side t x S) *
      ∏ i ∈ S, matchProb (intensity (fixedSide G side t O z) z) x i := by
  have he : armCost (onSide side t x S) (idle G side t x S) =
      ∏ i ∈ S, armAt G side t x i := by
    simp only [armCost,onSide,idle,← prod_const,prod_filter,armAt,prod_mul_distrib]
  rw [he,← prod_mul_distrib]
  exact one_le_prod₀ (fun i _ => arm_point hm hx hs ho i)

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
