import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthMoments

/-!
# Variance of pin counts and the bias of completed words
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

variable {I W K : Type*} {s q t : Pins I} {x : Bits I} {i : I} {b : Bool}

variable [Fintype I] [DecidableEq I]

variable {α β p a c r δ : ℝ} {ν : Option Bool → ℝ}

def pins (α β : ℝ) : Option Bool → ℝ
  | none => 1-α-β
  | some false => α
  | some true => β

theorem pins_law (ha : 0 ≤ α) (hb : 0 ≤ β) (hs : α+β ≤ 1) :
    Distribution (pins α β) := by
  constructor
  · intro j
    cases j with
    | none => rw [pins];linarith
    | some b => cases b <;> simp [pins,ha,hb]
  rw [Fintype.sum_option]
  simp [pins]
  ring

def random (I : Type*) [Fintype I] (ν : Option Bool → ℝ) := product (fun _ : I => ν)

omit [DecidableEq I] in
theorem level_count (s : Pins I) (a : Option Bool) :
    ((level s a).card : ℝ) = ∑ i, hit (s i = a) := by
  unfold level
  rw [← sum_boole]
  exact sum_congr rfl fun _ _ => by simp [hit]

theorem dispersion (hn : Distribution ν) (a : Option Bool) :
    mean (random I ν) (fun s => ((level s a).card - (Fintype.card I : ℝ)*ν a)^2) ≤
      Fintype.card I := by
  let g (b : Option Bool) := hit (b = a) - ν a
  have he (s : Pins I) :
      ((level s a).card - (Fintype.card I : ℝ)*ν a)^2 = (∑ i, g (s i))^2 := by
    simp [g,sum_sub_distrib,level_count]
  simp_rw [he]
  refine variance_bound hn g ?_ ?_
  · simp only [mean,g,mul_sub,sum_sub_distrib,← sum_mul,hn.total]
    simp [hit]
  have hu : ν a ≤ 1 := (single_le_sum (f := ν) (fun i _ => hn.pos i) (mem_univ a)).trans_eq hn.total
  have hl := hn.pos a
  intro b
  by_cases hb : b = a
  · simp only [g,hit_true hb]
    nlinarith
  simp only [g,hit_false hb]
  nlinarith

def weight (x : Bits I) := (univ.filter fun i => x i = true).card

omit [DecidableEq I] in
theorem weight_eq (x : Bits I) : (weight x : ℝ) = ∑ i, hit (x i = true) := by
  unfold weight
  rw [← sum_boole]
  exact sum_congr rfl fun _ _ => by simp [hit]

theorem expected_weight (hp : 0 ≤ p) (hp' : p ≤ 1) (s : Pins I) :
    mean (sample p s) (fun x => (weight x : ℝ)) = ones s + (holes s : ℝ)*p := by
  have he (i : I) : mean (sample p s) (fun x => hit (x i = true)) =
      hit (s i = some true) + hit (s i = none)*p := by
    rw [sample,site_mean (ν := fun j => bit p (s j)) (fun j => bit_law hp hp' _)
      i (fun b => hit (b = true))]
    cases h : s i with
    | none => simp [mean,bit]
    | some b => cases b <;> simp [mean,bit]
  simp only [weight_eq,mean_sum,he,sum_add_distrib,← sum_mul,ones,holes,level_count]

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
