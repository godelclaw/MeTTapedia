import Mettapedia.Combinatorics.WitnessRigidity.MomentLiftPopulation

/-!
# From raw moments to actual deletion experiments and back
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
theorem hidden (hk : k < Fintype.card W) (p : X → ℝ) (q : Y → ℝ)
    (f : X → ℕ) (g : Y → ℕ) :
    ¬ Exposes (population hk p f) (population hk q g) (record hk f) (record hk g)
      (trace (small hk)) (CompletionMoment.unit (valid (small hk))) k :=
  InspectionLift.no_cover hk _ _ _ _

theorem equivalence (hp : Law p) (hq : Law q)
    (hf : ∀ x, f x ≤ Fintype.card W) (hg : ∀ y, g y ≤ Fintype.card W)
    (hk : k < Fintype.card W) :
    Deletions (population hk p f) (population hk q g) (record hk f) (record hk g) ↔
      Agree k p q f g Nat.cast := by
  refine ⟨fun h P hd => ?_,deletions hp hq hf hg hk⟩
  have hh := moments (legal hp hf hk) (legal hq hg hk) h
    (InspectionLift.replay (small hk)) (hidden hk p q f g) P hd
  rw [← transfer p q hf hg hk]
  exact hh

theorem symmetrized (hp : Law p) (hq : Law q)
    (hf : ∀ x, f x ≤ Fintype.card W) (hg : ∀ y, g y ≤ Fintype.card W)
    (hk : k < Fintype.card W) :
    Small k (sample W p f) (sample W q g) (labels W f) (labels W g) ↔
      data k p f Nat.cast = data k q g Nat.cast :=
  (small_iff (law hp hf) (law hq hg) hk).symm.trans
    ((equivalence hp hq hf hg hk).trans agree_iff)

theorem exact_transfer (hp : Law p) (hq : Law q)
    (hf : ∀ x, f x ≤ Fintype.card W) (hg : ∀ y, g y ≤ Fintype.card W)
    (hk : k < Fintype.card W) :
    gap (population hk p f) (population hk q g) (weak (valid (small hk)) ∘ record hk f)
      (weak (valid (small hk)) ∘ record hk g) = gap p q f g := by
  rw [← gap_eq (legal hp hf hk).nn (legal hq hg hk).nn]
  have he : surplus (population hk p f) (population hk q g) (weak (valid (small hk)) ∘ record hk f)
      (weak (valid (small hk)) ∘ record hk g) = surplus p q f g := by
    funext j
    rw [surplus,distribution p hf,distribution q hg,surplus]
  rw [he]
  exact (transfer p q hf hg hk _).trans (gap_eq hp.nn hq.nn _ _)

end Mettapedia.Combinatorics.WitnessRigidity.MomentLift
