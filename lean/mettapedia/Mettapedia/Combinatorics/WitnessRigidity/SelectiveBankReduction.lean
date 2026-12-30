import Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankRejection

/-!
# From any randomized signed selector to worst-case promise majority
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation CrossMass Concentration PromiseDepth Real SkipSparse SkipLoad SkipTrace
open scoped Classical

noncomputable section

variable {I W K : Type} {Ω : Type*} [Fintype I] [Fintype Ω] {G : I → I → Prop}
variable {R : Bits I → W → Prop} {d : W} {F : K → Finset W} {x : Bits I}
variable {μ : Ω → ℝ} {a : Ω → K} {U : Ω → Finset I} {t : ℝ}

variable {s : ℕ}

theorem TraceLaw.circuit [Nonempty I] (h : TraceLaw R F μ U a t) (ht : 0 < t)
    (hg : Sparse G s) (hd : 99 * Fintype.card I ≤ (arcs G).card)
    (hp : Promise G R F d) (hs : Signed R) :
    ∃ (D : Finset K) (T : W → Pins I) (C : ↥D → Finset W),
      D.card ≤ 4*(Fintype.card I+1) ∧ (∀ k ∈ D, d ∈ F k) ∧
      Computes T C (fraction t) (1/3) := by
  obtain ⟨D,hc,hk,hl⟩ := h.reduce ht hp
  obtain ⟨T,C,hh⟩ := compile_gap hg hd hp hs (h.few_heavy ht) hk hl
  exact ⟨D,T,C,hc,hk,hh⟩

def thresholdExponent (t : ℝ) := 2 + slope (fraction t) (1-1/3)

theorem parameters (ht : 1 ≤ t) :
    0 < fraction t ∧ fraction t + 1/3 < 1 ∧ 2 < thresholdExponent t := by
  have he : 0 < fraction t := by
    unfold fraction
    have : 0 < t := by linarith
    positivity
  have hh : fraction t + 1/3 < 1 := by
    unfold fraction
    rw [← lt_sub_iff_add_lt,div_lt_iff₀ (by linarith)]
    linarith
  refine ⟨he,hh,?_⟩
  apply lt_add_of_pos_right
  exact div_pos (log_pos (by norm_num)) (log_pos ((one_lt_div he).mpr (by linarith)))

end

end Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
