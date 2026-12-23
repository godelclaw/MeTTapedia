import Mettapedia.Combinatorics.WitnessRigidity.InspectionLiftChannel

/-!
# Exact total variation on every set of readings
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
open LocalCertificate
variable {W I : Type*} [DecidableEq I] [Fintype W] [DecidableEq W] (L : Layout W I)
variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {f : X → W → Bool} {g : Y → W → Bool}
def noise (_ : Tape L) := 1 / (Fintype.card (Tape L) : ℝ)

theorem noise_law : Law (noise L) := by
  let _ : Nonempty (Tape L) := ⟨fun _ => ∅⟩
  have hn : (0 : ℝ) < Fintype.card (Tape L) := by exact_mod_cast Fintype.card_pos
  exact ⟨fun _ => by unfold noise; positivity, by
    unfold noise
    rw [sum_const,card_univ,nsmul_eq_mul,one_div,mul_inv_cancel₀ hn.ne']⟩

def complete (s : Finset I) := univ.filter (fun a => L.route a ⊆ s)

omit [DecidableEq W] in
theorem active (s : Finset I) (a : W) : a ∈ complete L s ↔ L.route a ⊆ s := by
  simp [complete]

def lifted (f : X → W → Bool) := expand (encode L) f

theorem region (hp : Law p) (hq : Law q) (f : X → W → Bool) (g : Y → W → Bool)
    (s : Finset I) :
    gap (tensor p (noise L)) (tensor q (noise L)) (read s ∘ lifted L f) (read s ∘ lifted L g) =
      gap p q (read (complete L s) ∘ f) (read (complete L s) ∘ g) := by
  apply exact hp hq (noise_law L)
    (F := fun x r => read s (encode L (f x) r)) (G := fun y r => read s (encode L (g y) r))
  · intro x y he b
    obtain ⟨e,he'⟩ := partner L (z := f x) (z' := g y) (s := s)
      (fun a ha => congrFun he ⟨a,(active L s a).mpr ha⟩)
    refine Fintype.sum_equiv e _ _ fun r => ?_
    have hh : read s (encode L (f x) r) = read s (encode L (g y) (e r)) :=
      funext fun i => he' r i.val i.property
    simp [hh,noise]
  intro x y r t he
  funext a
  exact necessary L (s := s) (z := f x) (z' := g y) r t
    (fun i hi => congrFun he ⟨i,hi⟩) a.val ((active L s a.val).mp a.property)

theorem same (hp : Law p) (hq : Law q) (s : Finset I) :
    Compatible (tensor p (noise L)) (tensor q (noise L)) (lifted L f) (lifted L g) s ↔
      Compatible p q f g (complete L s) := by
  rw [Compatible,Compatible,← gap_zero (tensor_law hp (noise_law L))
    (tensor_law hq (noise_law L)),← gap_zero hp hq,region L hp hq]

end Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
