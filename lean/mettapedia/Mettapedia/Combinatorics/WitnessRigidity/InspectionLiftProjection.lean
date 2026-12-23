import Mettapedia.Combinatorics.WitnessRigidity.InspectionLiftConverse

/-!
# Forgetting auxiliary randomness preserves the complete marginal law
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
open LocalCertificate
variable {X Y R Z : Type*} [Fintype X] [Fintype Y] [Fintype R]
variable {p : X → ℝ} {q : Y → ℝ} {u : R → ℝ}
variable {W I : Type*} {k : ℕ}
theorem marginal (p : X → ℝ) (hu : Law u) {f : X → Z} {a : X × R → Z}
    (h : ∀ x r, a (x,r) = f x) (z : Z) :
    mass (tensor p u) a z = mass p f z := by
  rw [mass_event,mass_event,tensor_mean]
  simp only [JointTest.bit,h,mean_const hu]
  rfl

theorem unchanged (p : X → ℝ) (q : Y → ℝ) (hu : Law u) {f : X → Z} {a : X × R → Z}
    {g : Y → Z} {b : Y × R → Z}
    (ha : ∀ x r, a (x,r) = f x) (hb : ∀ y r, b (y,r) = g y) (w : Z → ℝ) :
    CompletionMoment.contrast (tensor p u) (tensor q u) a b w =
      CompletionMoment.contrast p q f g w := by
  rw [CompletionMoment.contrast,CompletionMoment.contrast,tensor_mean,tensor_mean]
  simp only [Function.comp_apply,ha,hb,mean_const hu]
  rfl

theorem ignore (p : X → ℝ) (q : Y → ℝ) (hu : Law u)
    {f : X → W → Bool} {a : X × R → W → Bool} {g : Y → W → Bool} {b : Y × R → W → Bool}
    (ha : ∀ x r, a (x,r) = f x) (hb : ∀ y r, b (y,r) = g y) :
    Small k (tensor p u) (tensor q u) a b ↔ Small k p q f g := by
  unfold Small Compatible Equal
  apply forall_congr' fun s => ?_
  apply forall_congr' fun _ => ?_
  apply forall_congr' fun z => ?_
  rw [marginal p hu (f := read (A := fun _ => Bool) s ∘ f) (a := read (A := fun _ => Bool) s ∘ a)
    (fun x r => congrArg (read (A := fun _ => Bool) s) (ha x r)),marginal q hu (f := read (A := fun _ => Bool) s ∘ g) (a := read (A := fun _ => Bool) s ∘ b)
    (fun y r => congrArg (read (A := fun _ => Bool) s) (hb y r))]

theorem truth (L : Layout W I) (z : W → Bool) (x : Tape L) :
    flags (valid L) (encode L z x) = z := by
  ext a
  simp [flags,valid,inverse]

end Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
