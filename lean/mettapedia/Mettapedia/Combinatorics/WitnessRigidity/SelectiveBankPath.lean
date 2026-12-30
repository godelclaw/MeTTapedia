import Mettapedia.Combinatorics.WitnessRigidity.ProbeProjectionCertificate
import Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankConcentration

/-!
# Realizing the trace law from adaptive physical probes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation CrossMass Concentration PromiseDepth Real SkipSparse SkipLoad SkipTrace ProbeProjection LocalCertificate
open scoped Classical

noncomputable section

variable {I W K : Type} {Ω : Type*} [Fintype I] [Fintype Ω] {G : I → I → Prop}
variable {R : Bits I → W → Prop} {d : W} {F : K → Finset W} {x : Bits I}
variable {μ : Ω → ℝ} {a : Ω → K} {U : Ω → Finset I} {t : ℝ}

variable {s : ℕ}

variable {J : Type} {p : Wiring I J} {f : Ω → Bits I → K} {b : ℕ}

omit [Fintype I] in
theorem TraceLaw.of_paths (hμ : Distribution μ)
    (hc : mean μ (fun ω => ((U ω).card:ℝ)) ≤ t)
    (ho : ∀ ω x, Agrees (U ω) x → f ω ArcSample.blank = f ω x)
    (he : ∀ x, mean μ (fun ω => hit (¬Success (R x) F (f ω x))) ≤ 1/3) :
    TraceLaw R F μ U (fun ω => f ω ArcSample.blank) t := by
  refine ⟨hμ,hc,fun x => ?_⟩
  apply le_trans _ (he x)
  apply mean_support hμ
  intro ω _
  by_cases ha : Agrees (U ω) x
  · rw [ho ω x ha]
    simp [ha]
  rw [hit_false (fun h => ha h.1)]
  exact hit_nonneg _

omit [Fintype I] in
theorem TraceLaw.of_batch (hμ : Distribution μ) (hc : ∀ ω, p.Batch (f ω) b)
    (he : ∀ x, mean μ (fun ω => hit (¬Success (R x) F (f ω x))) ≤ 1/3) :
    ∃ U, TraceLaw R F μ U (fun ω => f ω ArcSample.blank) b := by
  choose U hu hl using fun ω => (hc ω).localize
  refine ⟨U,of_paths hμ (mean_le hμ fun ω _ => ?_) ?_ he⟩
  · exact_mod_cast hu ω
  intro ω x hx
  exact hl ω _ _ (fun i hi => (hx i hi).symm)

omit [Fintype I] in
theorem TraceLaw.of_tree [DecidableEq J] (p : Wiring I J)
    (A : Ω → QueryTree J Bool K b) (hμ : Distribution μ)
    (hc : mean μ (fun ω => (((A ω).trace (p.bit ArcSample.blank)).card:ℝ)) ≤ t)
    (he : ∀ x, mean μ (fun ω => hit (¬Success (R x) F ((A ω).run (p.bit x)))) ≤ 1/3) :
    TraceLaw R F μ (fun ω => p.support ((A ω).trace (p.bit ArcSample.blank)))
      (fun ω => (A ω).run (p.bit ArcSample.blank)) t := by
  apply of_paths (f := fun ω x => (A ω).run (p.bit x)) hμ _ _ he
  · refine le_trans (mean_support hμ (fun ω _ => ?_)) hc
    exact_mod_cast p.support_le ((A ω).trace (p.bit ArcSample.blank))
  intro ω x hx
  apply (A ω).indistinguishable
  intro j hj
  unfold Wiring.bit
  cases h : p.tap j with
  | none => rfl
  | some i =>
    have hh := hx i ((p.mem_support _ _).mpr ⟨j,hj,h⟩)
    simp [ArcSample.blank,hh]

end

end Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
