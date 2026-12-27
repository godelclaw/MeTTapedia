import Mettapedia.Computability.PNP.PNPv13JointEscape

/-!
# Rigidity exactly characterizes forced change of the public label
-/

noncomputable section
namespace Mettapedia.Computability.PNP.V13Joint

open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open scoped Classical
set_option autoImplicit false

attribute [local instance] V13QuantitativeEnsemble.worldFintype
variable {E : V13QuantitativeEnsemble} {θ : E.Parameter} {m t : ℕ} {j : E.TargetCoord θ m t}

theorem least_changes (h : Defined j) :
    IsLeast {r | ∃ Γ, Phases j Γ ∧ changes Γ = r} (publicGap j) := by
  have hp := h.law false
  have hq := h.law true
  have hl (Γ) (hh : Phases j Γ) : publicGap j ≤ changes Γ :=
    (variation_iff hp hq).mp (cuts_of_joint (margins_iff.mp hh) le_rfl)
  have hc : Cuts (marginal j false) (marginal j true) (outside E.publicInput E.publicInput)
      (publicGap j) := (variation_iff hp hq).mpr le_rfl
  obtain ⟨π,hπ,hr⟩ := (flux_iff hp hq hc.nonneg).mpr hc
  let Γ := asCoupling π (hπ.law hp)
  have hh : Phases j Γ := margins_iff.mpr hπ
  exact ⟨⟨Γ,hh,le_antisymm hr (hl Γ hh)⟩,fun _ ⟨Γ,hΓ,e⟩ => (hl Γ hΓ).trans e.le⟩

theorem marginal_pos (h : Defined j) {x : E.World θ m t} {d : Bool}
    (hx : 0 < (E.law θ m t).mass x) (hb : E.targetBit x j = d) : 0 < marginal j d x := by
  rw [marginal,phase_formula,ite_eq_left (show side j d x from hb)]
  exact div_pos hx (h d)

theorem rigid_iff (h : Defined j) : Rigid j ↔ publicGap j = 1 := by
  constructor
  · intro rigid
    obtain ⟨_,hΓ,he⟩ := (least_changes h).1
    exact he.symm.trans (rigid.changes_one hΓ)
  intro hg
  have hj := independent (h.law false) (h.law true)
  let Γ := asCoupling _ (hj.law (h.law false))
  have hΓ : Phases j Γ := margins_iff.mpr hj
  have hh : changes Γ = 1 := le_antisymm (at_most_one (flat_law Γ) _)
    (hg.ge.trans ((least_changes h).2 (show changes Γ ∈ _ from ⟨Γ,hΓ,rfl⟩)))
  have hs (x y : E.World θ m t) (hx : 0 < (E.law θ m t).mass x)
      (hy : 0 < (E.law θ m t).mass y) (ha : E.targetBit x j = false)
      (hb : E.targetBit y j = true) : E.publicInput x ≠ E.publicInput y :=
    (outside_one E.publicInput).mp hh x y (mul_pos (marginal_pos h hx ha) (marginal_pos h hy hb))
  intro x y hx hy he
  cases ha : E.targetBit x j <;> cases hb : E.targetBit y j
  · rfl
  · exact (hs x y hx hy ha hb he).elim
  · exact (hs y x hy hx hb ha he.symm).elim
  · rfl


end Mettapedia.Computability.PNP.V13Joint
