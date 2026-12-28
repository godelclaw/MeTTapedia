import Mettapedia.Combinatorics.WitnessRigidity.SkipLawCondition

/-!
# A uniform lower bound for all-zero cylinders
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipLaw
open Finset CrossMass CrossRead
open scoped Classical

variable {I : Type*}

noncomputable section

variable {G : I → I → Prop} {x y : Bits I} {i j : I} {S : Finset I}
variable [Fintype I] {m : Bits I → ℝ}
variable {F : Finset I} {z : Bits I}
variable {f : Bits I → ℝ}

theorem Pins.one_prob (h : Pins G F z m) (hi : i ∉ F) :
    (∑ x, m x * bit i x) ≤ 1 / 300 := by
  let f : Bits I → ℝ := fun _ => 1
  have hh := h.odds hi (show Ignores f i from fun _ _ _ => rfl) (fun _ => one_pos.le)
  have he := split_sum m f i
  simp only [f,mul_one,h.total] at hh he
  linarith

def ones (x : Bits I) := (univ.filter fun i => x i = true).card

theorem ones_bit (x : Bits I) : (ones x : ℝ) = ∑ i, bit i x := by simp [ones,bit,sum_boole]

theorem Pins.ones (h : Pins G ∅ z m) :
    (∑ x, m x * (ones x : ℝ)) ≤ Fintype.card I / 300 := by
  simp_rw [ones_bit,mul_sum]
  rw [sum_comm]
  exact (sum_le_sum (s := univ) (fun i _ => h.one_prob (notMem_empty i))).trans_eq
    (by simp; ring)

def Dark (S : Finset I) (x : Bits I) := ∀ i ∈ S, x i = false

theorem Pins.extend_zero (h : Pins G ∅ z m) (hi : i ∉ S) :
    299 / 300 * bulk m (Dark S) ≤ bulk m (Dark (insert i S)) := by
  let f (x : Bits I) : ℝ := if Dark S x then 1 else 0
  have hf : Ignores f i := by
    intro x y he
    have hh : Dark S x ↔ Dark S y := by
      exact forall_congr' fun j => forall_congr' fun hj => by
        rw [he j (show j ≠ i from fun h => hi (h ▸ hj))]
    simp only [f,hh]
  have hg : bulk m (Dark S) = ∑ x, m x * f x := by simp [bulk,keep,f,mul_ite]
  have hu : bulk m (Dark (insert i S)) = ∑ x, m x * (Quiet i x * f x) := by
    apply sum_congr rfl
    intro x _
    have he : Dark (insert i S) x ↔ x i = false ∧ Dark S x := by simp [Dark]
    cases hx : x i <;> by_cases hd : Dark S x <;> simp [keep,he,f,Quiet,hx,hd]
  rw [hg,hu,split_sum m f i]
  have hh := h.odds (notMem_empty i) hf (by intro x; unfold f; split <;> norm_num)
  linarith

theorem Pins.dark (h : Pins G ∅ z m) (S : Finset I) :
    (299 / 300 : ℝ)^S.card ≤ bulk m (Dark S) := by
  induction S using Finset.induction_on with
  | empty => simp [bulk,Dark,keep,h.total]
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,pow_succ']
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (h.extend_zero hi)

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipLaw
