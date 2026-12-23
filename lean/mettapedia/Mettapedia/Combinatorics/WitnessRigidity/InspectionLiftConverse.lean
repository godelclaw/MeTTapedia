import Mettapedia.Combinatorics.WitnessRigidity.InspectionLiftPatterns
import Mettapedia.Combinatorics.WitnessRigidity.InspectionLiftRestriction

/-!
# An absent joint cover forces agreement on every small group of witness outcomes
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W] {A : I → Type*}
variable {p : X → ℝ} {q : Y → ℝ} {f : X → ∀ i, A i} {g : Y → ∀ i, A i}
variable {t : (∀ i, A i) → W → Finset I} {w : (∀ i, A i) → W → ℝ}
variable {k r : ℕ}
variable {V : (∀ i, A i) → W → Prop}
open CompletionMoment
variable [DecidableEq W]
omit [DecidableEq W] in
theorem all_true {Z : Type*} (V : Z → W → Prop) (s : Finset W) :
    pattern s ∅ ∘ flags V =
      JointTest.bit (fun x : ℝ => x = s.card) ∘ amount (unit (restrict V s)) := by
  ext z
  have he : (∀ a ∈ s, flags V z a = true) ∧ (∀ b ∈ (∅ : Finset W), flags V z b = false) ↔
      amount (unit (restrict V s)) z = s.card := by
    simp [flags,count,restrict_count,card_filter_eq_iff]
  exact congrArg (fun P : Prop => if P then (1:ℝ) else 0) (propext he)

omit [DecidableEq W] in
theorem forced (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (ht : Local t (unit V)) (hn : ¬ Exposes p q f g t (unit V) k) :
    Intersections k p q (flags V ∘ f) (flags V ∘ g) := by
  intro s hs
  rw [← Function.comp_assoc,← Function.comp_assoc,all_true]
  by_contra hd
  have he := spectrum hp hq h (restrict_local ht s) ((Icc 1 s.card).image (Nat.cast : ℕ → ℝ))
    (fun z _ => levels V s z) (JointTest.bit (fun x : ℝ => x = s.card)) (sub_ne_zero.mpr hd)
  exact hn ((restrict_cover s he).mono (card_image_le.trans (by rw [Nat.card_Icc]; omega)))

theorem required (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (ht : Local t (unit V)) (hn : ¬ Exposes p q f g t (unit V) k) :
    Small k p q (flags V ∘ f) (flags V ∘ g) :=
  sufficient (forced hp hq h ht hn)

end Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
