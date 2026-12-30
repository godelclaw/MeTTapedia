import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthCounts
import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthMean

/-!
# Biased completions and the price of exposing one coordinate
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration
open scoped Classical

noncomputable section

variable {I W K : Type*} {s q t : Pins I} {x : Bits I} {i : I} {b : Bool}

variable [Fintype I] [DecidableEq I]

variable {p : ℝ} {C : Finset W} {T : W → Pins I} {w d l : ℕ}

def bit (p : ℝ) : Option Bool → Bool → ℝ
  | none, true => p
  | none, false => 1-p
  | some b, c => hit (c = b)

def sample (p : ℝ) (s : Pins I) := product (fun i => bit p (s i))

theorem bit_law (hp : 0 ≤ p) (hp' : p ≤ 1) (a : Option Bool) :
    Distribution (bit p a) := by
  constructor
  · intro b
    cases a with
    | none => cases b <;> simp [bit,hp,hp']
    | some c => exact hit_nonneg _
  cases a with
  | none => simp [bit]
  | some c => cases c <;> simp [bit]

theorem sample_law (hp : 0 ≤ p) (hp' : p ≤ 1) (s : Pins I) :
    Distribution (sample p s) := law fun _ => bit_law hp hp' _

omit [DecidableEq I] in
theorem sample_fits (h : sample p s x ≠ 0) : Fits s x := by
  intro i b hi
  by_contra he
  exact h (prod_eq_zero (mem_univ i) (by simp [bit,hi,he]))

theorem sample_split (p : ℝ) (hi : s i = none) (x : Bits I) :
    sample p s x = (1-p)*sample p (pin s i false) x + p*sample p (pin s i true) x := by
  let c := ∏ j ∈ univ.erase i, bit p (s j) (x j)
  have he (b) : sample p (pin s i b) x = hit (x i = b) * c := by
    unfold sample product
    dsimp only
    rw [← mul_prod_erase _ _ (mem_univ i),pin_here,bit]
    congr 1
    exact prod_congr rfl fun j hj => by rw [pin_there (mem_erase.mp hj).1]
  rw [he,he,sample,product,← mul_prod_erase _ _ (mem_univ i),hi]
  change bit p none (x i) * c = _
  cases x i <;> simp [bit]

theorem expose (p : ℝ) (hi : s i = none) (f : Bits I → ℝ) :
    mean (sample p s) f = (1-p)*mean (sample p (pin s i false)) f +
      p*mean (sample p (pin s i true)) f := by
  simp only [mean,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by rw [sample_split p hi x]; ring

/-- A column succeeds on a completion if one of its signed terms is true. -/
def DNF (T : W → Pins I) (C : Finset W) (x : Bits I) := ∃ y ∈ C, Fits (T y) x

def fail (p : ℝ) (T : W → Pins I) (C : Finset W) (s : Pins I) :=
  mean (sample p s) (fun x => hit (¬ DNF T C x))

theorem fail_le (hp : 0 ≤ p) (hp' : p ≤ 1) (T : W → Pins I) (C : Finset W) (s : Pins I) :
    fail p T C s ≤ 1 := by
  refine mean_le (sample_law hp hp' s) fun _ _ => ?_
  unfold hit
  split <;> norm_num

theorem fail_pin (p : ℝ) (hi : s i = none) (T : W → Pins I) (C : Finset W) :
    fail p T C s = (1-p)*fail p T C (pin s i false) + p*fail p T C (pin s i true) :=
  expose p hi _

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
