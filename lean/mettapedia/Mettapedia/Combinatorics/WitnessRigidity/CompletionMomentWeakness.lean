import Mettapedia.Combinatorics.WitnessRigidity.CompletionMomentPolynomial
import Mettapedia.Combinatorics.WitnessRigidity.LocalCertificateRelabel
import Mettapedia.Algebra.QuantaleWeakness

/-!
# Weakness of the set of locally verified completions

Multiplicity counts witness names, with each name counted at most once
even if it has several possible verification histories.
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
variable {k r : ℕ}

open Mettapedia.Algebra.QuantaleWeakness

def unit {Z : Type*} (V : Z → W → Prop) (z : Z) := JointTest.bit (V z)
def weak {Z : Type*} (V : Z → W → Prop) (z : Z) :=
  bennettWeakness (univ.filter (V z))

theorem count {Z : Type*} (V : Z → W → Prop) (z : Z) :
    amount (unit V) z = (weak V z : ℝ) := by
  simp [amount,unit,JointTest.bit,weak,bennettWeakness]

omit [Fintype W] in
theorem active {Z : Type*} (V : Z → W → Prop) (z : Z) (a : W) :
    unit V z a ≠ 0 ↔ V z a := by
  by_cases h : V z a <;> simp [unit,JointTest.bit,h]

theorem accepts {Z : Type*} (V : Z → W → Prop) (z : Z) :
    0 < weak V z ↔ ∃ a, V z a := by simp [weak,bennettWeakness,card_pos,Finset.Nonempty]

omit [Fintype W] [Fintype I] [DecidableEq I] in
theorem replay {V : (∀ i, A i) → W → Prop} :
    Local t (unit V) ↔
      ∀ z y a, V z a → (∀ i ∈ t z a, z i = y i) → t z a = t y a ∧ V y a := by
  constructor
  · intro h z y a ha he
    have hh := (active V z a).mpr ha
    obtain ⟨ht,hw⟩ := h z y a hh he
    exact ⟨ht,(active V y a).mp (hw ▸ hh)⟩
  intro h z y a ha he
  have hh := (active V z a).mp ha
  obtain ⟨ht,hw⟩ := h z y a hh he
  exact ⟨ht,by simp [unit,JointTest.bit,hh,hw]⟩

omit [Fintype I] [Fintype W] in
theorem trees {B : Type*} (u : W → QueryTree I B Bool k) :
    Local (fun z a => (u a).trace z) (unit (fun z a => (u a).run z = true)) := by
  apply replay.mpr
  intro z y a ha he
  exact ⟨LocalCertificate.trace_eq _ he, ((u a).indistinguishable he).symm.trans ha⟩

end Mettapedia.Combinatorics.WitnessRigidity.CompletionMoment
