import Mettapedia.Computability.PNP.PNPv13JointCost

/-!
# Closed criteria for both versions of neutrality
-/

noncomputable section
namespace Mettapedia.Computability.PNP.V13Joint

open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open scoped Classical
set_option autoImplicit false

attribute [local instance] V13QuantitativeEnsemble.worldFintype
variable {E : V13QuantitativeEnsemble} {θ : E.Parameter} {m t : ℕ} {j : E.TargetCoord θ m t}

variable {Γ : V13FiniteCoupling (E.World θ m t)} {b : ℝ} {coherent : Prop}

theorem guarded_budget (r : ℝ) :
    (∃ Γ, Phases j Γ ∧ changes Γ ≤ r ∧ Guarded Γ) ↔
      Defined j ∧ (∀ c, loadAt j c ≤ 1) ∧ pairGap j ≤ r ∧ ∀ c, diffAt j c ≤ r := by
  constructor
  · rintro ⟨Γ,h,hr,hg⟩
    exact ⟨h.defined,(hard (h.defined.law false) (h.defined.law true)).mp
      ⟨_,margins_iff.mp h,hr,guarded_iff.mp hg⟩⟩
  · rintro ⟨h,hh⟩
    obtain ⟨π,hπ,hr,hg⟩ := (hard (h.law false) (h.law true) (r := r)
      (u := E.publicInput) (v := E.publicInput) (f := scan) (g := scan)).mpr hh
    exact ⟨asCoupling π (hπ.law (h.law false)),margins_iff.mpr hπ,hr,guarded_iff.mpr hg⟩

theorem guarded_possible :
    (∃ Γ, Phases j Γ ∧ Guarded Γ) ↔ Defined j ∧ ∀ c, loadAt j c ≤ 1 := by
  constructor
  · rintro ⟨Γ,h,hg⟩
    have hh := (guarded_budget (j := j) (changes Γ)).mp ⟨Γ,h,le_rfl,hg⟩
    exact ⟨hh.1,hh.2.1⟩
  · rintro ⟨h,hh⟩
    obtain ⟨π,hπ,hg⟩ := ((guard_iff (h.law false) (h.law true) (u := E.publicInput)
      (v := E.publicInput) (f := scan) (g := scan)).trans pressure_iff).mpr
        (by intro c;rw [add_zero];exact hh c)
    exact ⟨asCoupling π (hπ.law (h.law false)),margins_iff.mpr hπ,guarded_iff.mpr hg⟩

theorem unconditional_possible :
    (∃ Γ, Phases j Γ ∧ Unconditional Γ) ↔ Defined j ∧ Balanced j := by
  constructor
  · rintro ⟨Γ,h,hu⟩
    exact ⟨h.defined,(sure_iff (h.defined.law false) (h.defined.law true)).mp
      ⟨_,margins_iff.mp h,unconditional_iff.mp hu⟩⟩
  · rintro ⟨h,hh⟩
    obtain ⟨π,hπ,hu⟩ := (sure_iff (h.law false) (h.law true) (f := scan) (g := scan)).mpr hh
    exact ⟨asCoupling π (hπ.law (h.law false)),margins_iff.mpr hπ,unconditional_iff.mpr hu⟩

theorem Valid.balanced (h : Valid j b coherent Γ) (hc : coherent) : Balanced j :=
  (unconditional_possible.mp ⟨Γ,h.1,h.unconditional hc⟩).2


end Mettapedia.Computability.PNP.V13Joint
