import MettapediaFourColor.SourceJointEarAbsorption

/-!
# Joint ear absorption adds distinct actual original vertices

The old original core and the original representatives of all selected
ears embed disjointly into the enlarged core. This counts actual source
vertices rather than quotient labels or presumed ancestry.
-/
namespace FourColor.SourceJointEarCount

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {X V E : Type} [Finite X]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (selected : Finset V)
  (F : NativeEarBatch.Form R selected) (core : V) (kept : core ∉ selected)
  (q : X → V) (label : V → X) (injective : Function.Injective label)
  (readback : ∀ v ∈ selected, q (label v) = v)

local notation "P" => SourceJointEarAbsorption.project R selected F core kept
local notation "c" => SourceJointEarAbsorption.marker R selected F core kept

include injective readback in
theorem lower : Nat.card {v // q v = core} + selected.card ≤
    Nat.card {v // (P ∘ q) v = c} := by
  let encode : {v // q v = core} ⊕ ↥selected → {v // (P ∘ q) v = c} :=
    Sum.elim
      (fun v => ⟨v.val,(congrArg P v.property).trans
        (SourceJointEarAbsorption.core_image R selected F core kept)⟩)
      (fun v => ⟨label v.val,by
        rw [Function.comp_apply,readback v.val v.property]
        exact SourceJointEarAbsorption.removed R selected F core kept v.val v.property⟩)
  have distinct (u : {v // q v = core}) (v : ↥selected) : u.val ≠ label v.val := by
    intro same
    have atCore : v.val = core := (readback v.val v.property).symm.trans
      ((congrArg q same).symm.trans u.property)
    exact kept (atCore ▸ v.property)
  have oneToOne : Function.Injective encode := by
    intro a b same
    have labels := congrArg (fun v : {v // (P ∘ q) v = c} => v.val) same
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Subtype.ext labels)
      | inr b => exact (distinct a b labels).elim
    | inr a =>
      cases b with
      | inl b => exact (distinct b a labels.symm).elim
      | inr b => exact congrArg Sum.inr (Subtype.ext (injective labels))
  have count := Nat.card_le_card_of_injective encode oneToOne
  have selectedCard : Nat.card ↥selected = selected.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  rwa [Nat.card_sum,selectedCard] at count

end
end FourColor.SourceJointEarCount
