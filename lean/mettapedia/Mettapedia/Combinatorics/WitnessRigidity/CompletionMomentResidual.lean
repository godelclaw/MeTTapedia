import Mettapedia.Combinatorics.WitnessRigidity.CompletionMomentIdentity

/-!
# Only records whose probability changes need to be considered
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.CompletionMoment
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W] {A : I → Type*}
variable {p : X → ℝ} {q : Y → ℝ} {f : X → ∀ i, A i} {g : Y → ∀ i, A i}
variable {t : (∀ i, A i) → W → Finset I} {w : (∀ i, A i) → W → ℝ}

variable {Z : Type*}

def imageSet (f : X → Z) (g : Y → Z) := univ.image f ∪ univ.image g

theorem on_image (p : X → ℝ) (f : X → Z) (u : Z → ℝ) {s : Finset Z}
    (h : ∀ x, f x ∈ s) :
    mean p (u ∘ f) = ∑ z ∈ s, mass p f z * u z := by
  unfold mean
  simp only [mass,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp [ite_mul,h x]

theorem by_record (p : X → ℝ) (q : Y → ℝ) (f : X → Z) (g : Y → Z) (u : Z → ℝ) :
    contrast p q f g u = ∑ z ∈ imageSet f g, (mass p f z - mass q g z) * u z := by
  rw [contrast,on_image _ _ _ (s := imageSet f g) (fun x =>
    mem_union_left _ (mem_image_of_mem f (mem_univ x))),
    on_image q g _ (s := imageSet f g) (fun y =>
      mem_union_right _ (mem_image_of_mem g (mem_univ y))),← sum_sub_distrib]
  exact sum_congr rfl fun z _ => (sub_mul ..).symm

theorem test_congr {f : X → Z} {g : Y → Z} {u v : Z → ℝ}
    (h : ∀ z, mass p f z ≠ mass q g z → u z = v z) :
    contrast p q f g u = contrast p q f g v := by
  rw [by_record,by_record]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : mass p f z = mass q g z
  · simp [hz]
  rw [h z hz]

theorem detectable {f : X → Z} {g : Y → Z} {u : Z → ℝ} (h : contrast p q f g u ≠ 0) :
    ∃ z, mass p f z ≠ mass q g z ∧ u z ≠ 0 := by
  by_contra! hz
  have he := test_congr (v := fun _ => 0) hz
  exact h (he.trans (by simp [contrast,mean]))

end Mettapedia.Combinatorics.WitnessRigidity.CompletionMoment
