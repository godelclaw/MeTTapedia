import Mettapedia.Computability.PNP.PNPv13JointEquivalent

/-!
# Local consistency and small obstructions in the faithful interface

A zero-probability phase is its own obstruction. Otherwise a finite list
of comparisons, two signed price lists and nonnegative coefficients
witness failure. All sizes below count positive-mass worlds.
-/

noncomputable section
namespace Mettapedia.Computability.PNP.V13Joint

open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical
set_option autoImplicit false

attribute [local instance] V13QuantitativeEnsemble.worldFintype
variable {E : V13QuantitativeEnsemble} {G : V13M4LayeredGeometry E}
  {C : V13M4LocalComponents E G}
variable {θ : E.Parameter} {m t : ℕ} {j : E.TargetCoord θ m t}
variable {b : ℝ} {coherent : Prop}

def marginal (j : E.TargetCoord θ m t) (d : Bool) :=
  phase (E.law θ m t) (side j d)

def Tested (j : E.TargetCoord θ m t) (b : ℝ) (coherent : Prop) : Prop :=
  ∀ s : Finset (Item E θ m t b coherent), s.card ≤ bound (marginal j false) (marginal j true) →
    ∃ Γ, Margins (E.law θ m t) (side j false) (side j true) Γ ∧ ∀ i ∈ s, i.val.Holds (flatten Γ)

def Obstruction (j : E.TargetCoord θ m t) (b : ℝ) (coherent : Prop) : Prop :=
  (∃ d, ¬ E.conditionDefinedAt θ m t (side j d)) ∨
  Refutation (marginal j false) (marginal j true) (fun i : Item E θ m t b coherent => i.val)

theorem local_iff : (∃ Γ, Valid j b coherent Γ) ↔ Tested j b coherent := by
  constructor
  · rintro ⟨Γ,h,hΓ⟩ s _
    exact ⟨Γ,h,fun i _ => hΓ i⟩
  intro h
  obtain ⟨_,h0,_⟩ := h ∅ (by simp)
  have hp := phase_law h0.defined.1
  have hq := phase_law h0.defined.2
  apply (exists_iff (P := fun π => ∀ i : Item E θ m t b coherent, i.val.Holds π)
    (B := side j true) h0.defined.1).mpr
  apply assemble (D := fun i : Item E θ m t b coherent => i.val) hp hq
  intro s hs
  obtain ⟨Γ,hΓ,hi⟩ := h s hs
  exact ⟨_,margins_iff.mp hΓ,hi⟩

theorem obstruction_iff : (¬ ∃ Γ, Valid j b coherent Γ) ↔ Obstruction j b coherent := by
  constructor
  · intro hn
    by_cases h : ∀ d, E.conditionDefinedAt θ m t (side j d)
    · right
      have ha : (E.law θ m t).conditionDefined (side j false) := h false
      have hb : (E.law θ m t).conditionDefined (side j true) := h true
      apply (impossible_iff (phase_law ha) (phase_law hb)).mp
      exact fun he => hn ((exists_iff ha).mpr he)
    exact Or.inl (not_forall.mp h)
  rintro (⟨d,hd⟩ | he) ⟨Γ,h,hΓ⟩
  · cases d
    · exact hd h.defined.1
    exact hd h.defined.2
  exact (impossible_iff (phase_law h.defined.1) (phase_law h.defined.2)).mpr he
    ⟨_,margins_iff.mp h,hΓ⟩

theorem record_of_tests (G : V13M4LayeredGeometry E) (C : V13M4LocalComponents E G)
    {B : E.Parameter → ℕ → ℕ → ℝ} (hb : ∀ θ m t, 0 ≤ B θ m t)
    (ht : ∀ θ m t (j : E.TargetCoord θ m t), Tested j (B θ m t) coherent) :
    ∃ D : V13D48CompatibleCouplings E G C, D.couplingLeakageBound = B ∧
      (coherent → V13Definition7NeutralPairCoherence E G C D) :=
  (record_iff G C hb).mpr fun θ m t j => local_iff.mpr (ht θ m t j)

theorem failure_iff (G : V13M4LayeredGeometry E) (C : V13M4LocalComponents E G)
    {B : E.Parameter → ℕ → ℕ → ℝ} (hb : ∀ θ m t, 0 ≤ B θ m t) :
    (¬ ∃ D : V13D48CompatibleCouplings E G C, D.couplingLeakageBound = B ∧
      (coherent → V13Definition7NeutralPairCoherence E G C D)) ↔
      ∃ θ m t, ∃ j : E.TargetCoord θ m t, Obstruction j (B θ m t) coherent := by
  rw [record_iff G C hb]
  simp only [not_forall,obstruction_iff]

end Mettapedia.Computability.PNP.V13Joint
