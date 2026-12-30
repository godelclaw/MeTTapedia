import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthFanIn
import Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankWitnessCount

/-!
# The price of ambiguity on the blank input
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation CrossMass Concentration PromiseDepth Real SkipSparse SkipLoad SkipTrace
open scoped Classical

noncomputable section

variable {I W K : Type} {Ω : Type*} [Fintype I] [Fintype Ω] {G : I → I → Prop}
variable {R : Bits I → W → Prop} {d : W} {F : K → Finset W} {x : Bits I}
variable {μ : Ω → ℝ} {a : Ω → K} {U : Ω → Finset I} {t : ℝ}

variable {s : ℕ}

variable [Fintype W]

/-- Count only indices which can succeed on the blank input.
The rest of the list is unrestricted. -/
theorem ambiguity [Nonempty I] [Fintype K] (h : TraceLaw R F μ U a t) (ht : 0 < t)
    (hg : Sparse G s) (hd : 99 * Fintype.card I ≤ (arcs G).card)
    (hp : Promise G R F d) (hs : Signed R) :
    let k := ((positives d F).card:ℝ)
    fraction t*Fintype.card I * log (4/3) < k*log (1+4*Fintype.card W/k) := by
  obtain ⟨D,T,C,_,hk,hg⟩ := h.circuit ht hg hd hp hs
  have hc : Fintype.card ↥D ≤ (positives d F).card := by
    rw [Fintype.card_coe]
    exact card_le_card (fun i hi => mem_positives.mpr (hk i hi))
  have hl := fan_in hg (by unfold fraction;positivity) (by norm_num)
    (by norm_num : (0:ℝ) < 1/4) (by norm_num) (by norm_num)
    (show (Fintype.card ↥D:ℝ) ≤ (positives d F).card by exact_mod_cast hc)
  rw [show (1:ℝ)/(1-1/4) = 4/3 by norm_num,
    show (1/3:ℝ)/(1/3-1/4) = 4 by norm_num] at hl
  exact hl

end

end Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
