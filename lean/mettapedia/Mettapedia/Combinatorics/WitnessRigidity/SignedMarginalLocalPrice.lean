import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalBoundary

/-!
# The sharp variation bound needs only local positivity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
open Finset LocalDistribution
open scoped Classical

variable {V A M : Type*} [Fintype V] [DecidableEq V] [Fintype A] [AddCommGroup M]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → M}

noncomputable section

variable {F : Visible V} {p q : Data V A M}
variable {H : Visible V} {u v : (V → A) → M} {e : V → A}

variable {z : (V → A) → ℤ}

theorem restrict_nonneg (d : V → A) (hs : ∀ a, 0 ≤ observe z s a) (a : V → A) :
    0 ≤ restrict d s z a := by
  by_cases h : ∃ b, reset d b s = a
  · obtain ⟨b,rfl⟩ := h
    have he (c : V → A) : reset d c s = reset d b s ↔ Agrees s c b := by
      constructor
      · intro e i hi
        simpa [reset,hi] using congrFun e i
      · intro h
        funext i
        by_cases hi : i ∈ s
        · simp [reset,hi,h i hi]
        · simp [reset,hi]
    simpa only [restrict,he,observe] using hs b
  · push Not at h
    simp [restrict,h]

theorem restrict_variation (d : V → A) (hs : ∀ a, 0 ≤ observe z s a) :
    variation (restrict d s z) = ∑ a, z a := by
  unfold variation
  simp_rw [abs_of_nonneg (restrict_nonneg d hs _)]
  exact sum_fiberwise univ (fun a => reset d a s) z

/-- This bound also applies when no global nonnegative extension exists.
Equality already occurs for data from a single constant-mass atom. -/
theorem local_upper (d : V → A) (hf : Lower F)
    (hz : ∀ s, F s → ∀ a, 0 ≤ observe z s a) :
    variation (project d F z) ≤ price F * ∑ a, z a := by
  rw [formula]
  unfold variation price
  simp only [Finset.sum_apply,sum_mul]
  apply le_trans (sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _))
  rw [sum_comm]
  apply sum_le_sum
  intro s _
  change (∑ a, |coefficient F s • restrict d s z a|) ≤ _
  simp_rw [zsmul_eq_mul,abs_mul,← mul_sum]
  by_cases hs : F s
  · exact le_of_eq (congrArg (|coefficient F s| * ·) (restrict_variation d (hz s hs)))
  · simp [zero_off hf hs]

theorem local_negative (hf : Lower F) (hw : Sparse d F z)
    (hz : ∀ s, F s → ∀ a, 0 ≤ observe z s a) :
    2 * negative z ≤ (price F - 1) * ∑ a, z a := by
  have he := local_upper d hf hz
  rw [(fixed_iff hf d z).mpr hw,variation_eq] at he
  rw [sub_mul,one_mul]
  omega

theorem six_price {G : SimpleGraph V} (hn : 6 < Fintype.card V)
    (hw : Sparse d (radius 6) z) (hz : Legal G 6 z) :
    2 * negative z ≤ (radiusPrice (Fintype.card V) 6 - 1) * ∑ a, z a := by
  rw [← radius_price hn]
  exact local_negative (lower_radius _) hw hz.nonnegative

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
