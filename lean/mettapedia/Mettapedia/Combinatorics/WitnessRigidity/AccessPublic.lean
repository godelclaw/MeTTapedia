import Mettapedia.Combinatorics.WitnessRigidity.AccessProduct
import Mettapedia.Combinatorics.WitnessRigidity.AccessTree

/-!
# Shared advice with access to the full input

Fixing one advice label leaves each output computable at bounded
degree. The direct product bound limits how many inputs it can
serve simultaneously. Sum over labels, allowing unequal prices and
an arbitrary promise. The transcript need not compress the input.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Access

open Observation

variable {X J H B L K : Type*} [Field K] [Fintype X] [Fintype H] [Fintype B]
  [DecidableEq B] [Fintype L] [DecidableEq L] {p : X → Finset (B × L)}
  {r : B → B × L → K} {d e w : ℕ}

theorem count_labels (valid : X → H → Prop) [∀ x, DecidablePred (valid x)]
    (μ : H → ℕ) {m : ℕ} (limit : ∀ h, #{x | valid x h} ≤ m)
    (many : ∀ x, w ≤ ∑ h with valid x h, μ h) :
    Fintype.card X * w ≤ (∑ h, μ h) * m := by
  calc
    _ = ∑ _x : X, w := by simp
    _ ≤ ∑ x, ∑ h with valid x h, μ h := sum_le_sum fun x _ => many _
    _ = ∑ h, μ h * #{x | valid x h} := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun h _ => ?_
      rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
    _ ≤ _ := by
      rw [sum_mul]
      exact sum_le_sum fun h _ => Nat.mul_le_mul_left _ (limit _)

theorem weighted_product [DecidableEq X] {g : H → B → X → K} (inj : Function.Injective p)
    (ok : ∀ b i, i ∈ row L b → r b i ≠ 0 ∧ r b i ≠ 1)
    (deg : ∀ h b, g h b ∈ power (bits K p) d)
    (S : H → Finset X)
    (valid : ∀ h x, x ∈ S h → ∀ b, g h b x = phase (r b) (row L b) (p x))
    (μ : H → ℕ) (many : ∀ x, w ≤ ∑ h with x ∈ S h, μ h) :
    Fintype.card X * w ≤
      (∑ h, μ h) * volume L ((Fintype.card L+d)/2) ^ Fintype.card B := by
  refine count_labels (fun x h => x ∈ S h) μ (fun h => ?_) many
  have small (b : B) : (fun x : S h => phase (r b) (row L b) (p x)) ∈
      power (bits K (fun x : S h => p x)) d := by
    have low := pullback (W := bits K (fun x : S h => p x)) (e := 1)
      (Subtype.val : S h → X) (by rintro _ ⟨i,rfl⟩; exact read_bit K _ i) (deg h b)
    rw [mul_one] at low
    convert low using 1
    exact funext fun x => (valid _ _ x.property b).symm
  have le := product_bound (p := fun x : S h => p x) (inj.comp Subtype.val_injective) ok small
  simpa using le

theorem product_advice [DecidableEq K] {g : H → B → X → K} (inj : Function.Injective p)
    (ok : ∀ b i, i ∈ row L b → r b i ≠ 0 ∧ r b i ≠ 1)
    (deg : ∀ h b, g h b ∈ power (bits K p) d)
    (valid : ∀ x, ∃ h, ∀ b, g h b x = phase (r b) (row L b) (p x)) :
    Fintype.card X ≤
      Fintype.card H * volume L ((Fintype.card L+d)/2) ^ Fintype.card B := by
  classical
  let S h := univ.filter (fun x => ∀ b, g h b x = phase (r b) (row L b) (p x))
  have many (x : X) : 1 ≤ ∑ h with x ∈ S h, (1:ℕ) := by
    obtain ⟨h,hh⟩ := valid x
    rw [sum_const,smul_eq_mul,mul_one]
    exact card_pos.mpr ⟨h,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hh⟩⟩⟩
  simpa using weighted_product inj ok deg S (fun _ _ m => (mem_filter.mp m).2)
    (fun _ => 1) many

theorem public_probes [DecidableEq K] {Y : Type*} {c : X → J → Bool} (f : Y → K)
    {t : B → Tree J H Y} (inj : Function.Injective p)
    (ok : ∀ b i, i ∈ row L b → r b i ≠ 0 ∧ r b i ≠ 1)
    (cheap : ∀ j, (fun x => if c x j then (1:K) else 0) ∈ power (bits K p) e)
    (depth : ∀ b, (t b).probes ≤ d)
    (valid : ∀ x, ∃ h, ∀ b, f ((t b).eval (c x) h) = phase (r b) (row L b) (p x)) :
    Fintype.card X ≤
      Fintype.card H * volume L ((Fintype.card L+d*e)/2) ^ Fintype.card B :=
  product_advice (g := fun h b x => f ((t b).eval (c x) h)) inj ok
    (fun h b => power_mono (Nat.mul_le_mul_right _ (depth b)) ((t b).fixed f h cheap)) valid

end Mettapedia.Combinatorics.WitnessRigidity.Access
