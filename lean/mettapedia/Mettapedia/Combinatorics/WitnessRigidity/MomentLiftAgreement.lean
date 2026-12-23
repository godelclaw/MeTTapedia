import Mettapedia.Combinatorics.WitnessRigidity.MomentLiftSample

/-!
# Matching moments give identical laws on every small group of names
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
theorem chance (p : X → ℝ) (hf : ∀ x, f x ≤ Fintype.card W) (s : Finset W) :
    mean (sample W p f) (pattern s ∅ ∘ labels W f) =
      mean p (fun x => ((f x).choose s.card : ℝ) / (Fintype.card W).choose s.card) := by
  rw [mean,Fintype.sum_sigma]
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [← moment s (hf x),mean,mul_sum]
  exact sum_congr rfl fun i _ => mul_assoc ..

theorem formula (p : X → ℝ) (hf : ∀ x, f x ≤ Fintype.card W) (s : Finset W) :
    mean (sample W p f) (pattern s ∅ ∘ labels W f) =
      mean p (fun x => (descPochhammer ℝ s.card).eval (f x : ℝ)) /
        s.card.factorial / (Fintype.card W).choose s.card := by
  rw [chance p hf]
  simp only [mean,Nat.cast_choose_eq_descPochhammer_div,div_eq_mul_inv,sum_mul,mul_assoc]

theorem groups (hf : ∀ x, f x ≤ Fintype.card W) (hg : ∀ y, g y ≤ Fintype.card W)
    (h : Agree k p q f g Nat.cast) :
    Small k (sample W p f) (sample W q g) (labels W f) (labels W g) := by
  apply sufficient
  intro s hs
  rw [formula p hf,formula q hg]
  have he := sub_eq_zero.mp (h (descPochhammer ℝ s.card)
    (by rwa [descPochhammer_natDegree]))
  exact congrArg (fun u : ℝ => u / s.card.factorial / (Fintype.card W).choose s.card) he

theorem deletions (hp : Law p) (hq : Law q)
    (hf : ∀ x, f x ≤ Fintype.card W) (hg : ∀ y, g y ≤ Fintype.card W)
    (hk : k < Fintype.card W) (h : Agree k p q f g Nat.cast) :
    Deletions (LocalCertificate.tensor (sample W p f) (noise (small hk)))
      (LocalCertificate.tensor (sample W q g) (noise (small hk)))
      (lifted (small hk) (labels W f)) (lifted (small hk) (labels W g)) :=
  (small_iff (law hp hf) (law hq hg) hk).mpr (groups hf hg h)

end Mettapedia.Combinatorics.WitnessRigidity.MomentLift
