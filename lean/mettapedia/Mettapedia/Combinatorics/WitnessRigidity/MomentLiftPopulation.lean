import Mettapedia.Combinatorics.WitnessRigidity.MomentLiftAgreement

/-!
# Exact preservation of the input count law in a deletion experiment
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MomentLift
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
open InspectionLift MomentPrice CompletionMoment
variable {W : Type*} [Fintype W] [DecidableEq W] {k n : ℕ}
variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {f : X → ℕ} {g : Y → ℕ}
open LocalCertificate
def population (hk : k < Fintype.card W) (p : X → ℝ) (f : X → ℕ) :=
  tensor (sample W p f) (noise (small hk))

def record (hk : k < Fintype.card W) (f : X → ℕ) :=
  lifted (small hk) (labels W f)

theorem legal (hp : Law p) (hf : ∀ x, f x ≤ Fintype.card W) (hk : k < Fintype.card W) :
    Law (population hk p f) := tensor_law (law hp hf) (noise_law _)

omit [Fintype X] in
theorem output (hk : k < Fintype.card W) (f : X → ℕ)
    (z : Row W f × Tape (small hk)) :
    weak (valid (small hk)) (record hk f z) = f z.1.1 :=
  (tally_lift (small hk) (labels W f) z.1 z.2).trans (size _)

theorem distribution (p : X → ℝ) (hf : ∀ x, f x ≤ Fintype.card W) (hk : k < Fintype.card W)
    (j : ℕ) :
    mass (population hk p f) (weak (valid (small hk)) ∘ record hk f) j = mass p f j := by
  refine Eq.trans ?_ (same_mass p hf j)
  exact marginal _ (noise_law _) (fun r t => tally_lift _ _ r t) _

theorem statistic (p : X → ℝ) (hf : ∀ x, f x ≤ Fintype.card W) (hk : k < Fintype.card W)
    (u : ℕ → ℝ) :
    mean (population hk p f) (u ∘ weak (valid (small hk)) ∘ record hk f) = mean p (u ∘ f) := by
  rw [population,tensor_mean]
  simp only [Function.comp_apply,output,mean_const (noise_law _)]
  exact expect p hf (u ∘ f)

theorem transfer (p : X → ℝ) (q : Y → ℝ) (hf : ∀ x, f x ≤ Fintype.card W)
    (hg : ∀ y, g y ≤ Fintype.card W) (hk : k < Fintype.card W) (u : ℕ → ℝ) :
    contrast (population hk p f) (population hk q g) (record hk f) (record hk g)
      (u ∘ weak (valid (small hk))) = contrast p q f g u :=
  congrArg₂ (· - ·) (statistic p hf hk u) (statistic q hg hk u)

end Mettapedia.Combinatorics.WitnessRigidity.MomentLift
