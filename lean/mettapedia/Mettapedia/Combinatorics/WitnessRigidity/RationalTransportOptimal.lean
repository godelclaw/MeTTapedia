import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportSubsets

/-!
# Optimality survives moving to smaller support, including after a change of marginals
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
open Finset
open scoped Classical
open JointTest TreeTransport UniformTransport

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
variable {u : I × X × Y → ℝ} {w : X ⊕ Y → ℝ}
variable {p : X → ℝ} {q : Y → ℝ}
theorem preserves {π ρ : X × Y → ℝ} {d : X → Y → ℝ} {r : X → ℝ} {s : Y → ℝ}
    (hj : Joint p q π) (hb : Best p q π d) (hr : Law r) (hk : Joint r s ρ)
    (hu : Uses π ρ) : Best r s ρ d := by
  have hh : ∃ z, 0 < ρ z := by
    by_contra! h
    have hz := sum_nonpos (s := univ) (fun z _ => h z)
    rw [(hk.law hr).total] at hz
    exact one_pos.not_ge hz
  obtain ⟨t,ht,he⟩ := endpoint hj.nn hu hh
  have he' (z) : t * ρ z ≤ π z := by
    simpa [sub_eq_add_neg,← sub_nonneg] using he.1 z
  intro σ hσ
  have hc := combine (sub_joint hj hk he') (scale hσ ht.le)
  rw [sub_add_cancel,sub_add_cancel] at hc
  have hl := hb _ hc
  rw [cost_add,cost_sub,cost_scale,cost_scale] at hl
  apply le_of_mul_le_mul_left _ ht
  linarith

end Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
