import Mettapedia.Combinatorics.WitnessRigidity.MomentLiftUniform

/-!
# The law of a uniformly colored row conditional on its weight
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
abbrev Row (W : Type*) [Fintype W] (f : X → ℕ) := Σ x, Facet W (f x)

def sample (W : Type*) [Fintype W] (p : X → ℝ) (f : X → ℕ) (r : Row W f) :=
  p r.1 * uniform W (f r.1) r.2

def labels (W : Type*) [Fintype W] [DecidableEq W] (f : X → ℕ) (r : Row W f) :=
  color r.2.val

omit [DecidableEq W] [Fintype X] in
theorem counts (r : Row W f) : r.2.val.card = f r.1 := (mem_powersetCard.mp r.2.property).2

omit [Fintype X] in
theorem size (r : Row W f) : tally (labels W f r) = f r.1 :=
  (tally_color _).trans (counts r)

omit [DecidableEq W] in
theorem law (hp : Law p) (hf : ∀ x, f x ≤ Fintype.card W) : Law (sample W p f) := by
  refine ⟨fun r => mul_nonneg (hp.nn r.1) ((uniform_law (hf r.1)).nn r.2),?_⟩
  rw [Fintype.sum_sigma]
  refine Eq.trans (sum_congr rfl fun x _ => ?_) hp.total
  simp only [sample,← mul_sum,(uniform_law (hf x)).total,mul_one]

omit [DecidableEq W] in
theorem expect (p : X → ℝ) (hf : ∀ x, f x ≤ Fintype.card W) (u : X → ℝ) :
    mean (sample W p f) (fun r => u r.1) = mean p u := by
  rw [mean,Fintype.sum_sigma]
  refine sum_congr rfl fun x _ => ?_
  simp only [sample,← sum_mul,← mul_sum,(uniform_law (hf x)).total,mul_one]

theorem same_mass (p : X → ℝ) (hf : ∀ x, f x ≤ Fintype.card W) (j : ℕ) :
    mass (sample W p f) (tally ∘ labels W f) j = mass p f j := by
  rw [mass_event,mass_event]
  convert expect p hf (JointTest.bit fun x => f x = j) using 2
  ext r
  simp [JointTest.bit,size]

end Mettapedia.Combinatorics.WitnessRigidity.MomentLift
