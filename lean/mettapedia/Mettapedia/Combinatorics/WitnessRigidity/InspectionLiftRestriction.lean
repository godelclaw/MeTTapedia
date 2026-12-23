import Mettapedia.Combinatorics.WitnessRigidity.CompletionMomentSharp

/-!
# Restricting a local verifier to any chosen list of names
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
def flags {Z : Type*} (V : Z → W → Prop) (z : Z) (a : W) := decide (V z a)
def restrict {Z : Type*} (V : Z → W → Prop) (s : Finset W) (z : Z) (a : W) :=
  a ∈ s ∧ V z a

omit [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I] in
theorem restrict_local (ht : Local t (unit V)) (s : Finset W) :
    Local t (unit (restrict V s)) := by
  apply replay.mpr
  intro z y a ha he
  obtain ⟨hh,hv⟩ := replay.mp ht z y a ha.2 he
  exact ⟨hh,ha.1,hv⟩

omit [Fintype W] [DecidableEq W] in
theorem restrict_cover (s : Finset W) (h : Exposes p q f g t (unit (restrict V s)) k) :
    Exposes p q f g t (unit V) k := by
  obtain ⟨z,hz,b,hb,hv,he⟩ := h
  exact ⟨z,hz,b,hb,fun a ha => (active V z a).mpr
    (((active _ _ _).mp (hv a ha)).2),he⟩

omit [DecidableEq W] in
theorem restrict_count {Z : Type*} (V : Z → W → Prop) (s : Finset W) (z : Z) :
    weak (restrict V s) z = (s.filter (V z)).card := by
  unfold weak Mettapedia.Algebra.QuantaleWeakness.bennettWeakness
  congr 1
  ext a
  simp [restrict]

omit [DecidableEq W] in
theorem levels {Z : Type*} (V : Z → W → Prop) (s : Finset W) (z : Z)
    (hn : amount (unit (restrict V s)) z ≠ 0) :
    amount (unit (restrict V s)) z ∈ (Icc 1 s.card).image (Nat.cast : ℕ → ℝ) := by
  rw [count,restrict_count] at hn ⊢
  exact mem_image_of_mem _ (mem_Icc.mpr
    ⟨Nat.pos_of_ne_zero (by exact_mod_cast hn),card_filter_le _ _⟩)

end Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
