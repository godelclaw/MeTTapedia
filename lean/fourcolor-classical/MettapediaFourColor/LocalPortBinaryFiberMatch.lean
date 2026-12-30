import MettapediaFourColor.LocalPortBinaryJointMass

/-!
# A reversible assignment preserving all common choices
-/
namespace FourColor.Augment.Local.Port.Vertex.Binary
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

namespace Restore
variable {K G : SimpleGraph W} {S T : Finset (W → Ink)} {z : Fin 6 → W} {w : Word 6}
  {x y t : W} {I : W → Prop}

section
variable {α β : Type} [DecidableEq β] {A B : Finset α}
attribute [local instance] Classical.propDecidable

/-- An abstract choice only within one fibre. No ordering of the
elements and no global choice of a preferred colouring is needed. -/
theorem match_fibres (l : α → β)
    (size : ∀ i, (A.filter fun p => l p = i).card = (B.filter fun p => l p = i).card) :
    ∃ e : A ≃ B, ∀ p : A, l (e p) = l p := by
  let label (T : Finset α) (p : T) := l p
  let fibre (T : Finset α) (i : β) := {p : T // label T p = i}
  let view (T : Finset α) (i : β) : fibre T i ≃ ↥(T.filter fun p => l p = i) :=
    ⟨fun p => ⟨p.val.val,Finset.mem_filter.mpr ⟨p.val.property,p.property⟩⟩,
      fun p => ⟨⟨p.val,(Finset.mem_filter.mp p.property).1⟩,(Finset.mem_filter.mp p.property).2⟩,
      fun _ => rfl,fun _ => rfl⟩
  let inner (i : β) : fibre A i ≃ fibre B i :=
    (view A i).trans ((Fintype.equivOfCardEq
      (by rw [Fintype.card_coe,Fintype.card_coe,size])).trans (view B i).symm)
  refine ⟨(Equiv.sigmaFiberEquiv (label A)).symm.trans
    ((Equiv.sigmaCongrRight inner).trans (Equiv.sigmaFiberEquiv (label B))),?_⟩
  intro p
  exact (inner (label A p) ⟨p,rfl⟩).property

/-- Fix the overlap pointwise and match only the two remainders. -/
theorem match_fix (l : α → β)
    (size : ∀ i, (A.filter fun p => l p = i).card = (B.filter fun p => l p = i).card) :
    ∃ e : A ≃ B, (∀ p : A, l (e p) = l p) ∧ (∀ p : A, p.val ∈ B → (e p).val = p.val) := by
  classical
  let tag (p : α) := if p ∈ A ∧ p ∈ B then some p else none
  let m := fun p => (l p,tag p)
  have both (i : β) (p : α) :
      A.filter (fun q => m q = (i,some p)) = B.filter (fun q => m q = (i,some p)) := by
    ext q
    simp only [Finset.mem_filter,m,Prod.mk.injEq,tag]
    split <;> simp
    tauto
  have equal (t : β × Option α) :
      (A.filter fun p => m p = t).card = (B.filter fun p => m p = t).card := by
    rcases t with ⟨i,_|p⟩
    · have h (U : Finset α) (e : A ∩ B ⊆ U) :
          (U.filter fun p => m p = (i,none)).card =
            (U.filter fun p => l p = i).card - ((A ∩ B).filter fun p => l p = i).card := by
        have sub := Finset.filter_subset_filter (fun p => l p = i) e
        rw [← Finset.card_sdiff_of_subset sub]
        congr 1
        ext p
        simp only [m,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_inter,Prod.mk.injEq,tag]
        split <;> simp <;> tauto
      rw [h A Finset.inter_subset_left,h B Finset.inter_subset_right,size]
    rw [both]
  obtain ⟨e,g⟩ := match_fibres (A := A) (B := B) m equal
  refine ⟨e,fun p => congrArg Prod.fst (g p),?_⟩
  intro p hp
  have t : tag (e p) = tag p := congrArg Prod.snd (g p)
  unfold tag at t
  rw [ite_eq_left (show p.val ∈ A ∧ p.val ∈ B from ⟨p.property,hp⟩)] at t
  split at t
  · exact Option.some.inj t
  contradiction

end

end Restore

end
end FourColor.Augment.Local.Port.Vertex.Binary
