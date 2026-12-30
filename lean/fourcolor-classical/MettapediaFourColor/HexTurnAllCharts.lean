import MettapediaFourColor.HexTurnJoint
import MettapediaFourColor.HexTurnChart

/-!
# Filling without individual bounds on the two palettes
-/
namespace FourColor.HexTurn
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {I A B V : Type} {G : SimpleGraph V} {D : V → Prop}
  {h : Chart I A B V}
  [Fintype I] [Fintype A] [Fintype B]

/-- Every first-side and second-side assignment returned by the matching
argument is a function on sites. A site may occur in many holes. -/
theorem Chart.Includes.joint (inc : h.Includes G D)
    (pair : Paired h.first h.second)
    (da : ∀ i, Function.Injective (h.first i)) (db : ∀ i, Function.Injective (h.second i))
    (ca : Tied h.first) (cb : Tied h.second)
    (size : 2 * Fintype.card I + 2 ≤ Fintype.card A + Fintype.card B) :
    ∃ t, Matches G D t := by
  have sheet : Net.Sheet h.first h.second := ⟨pair.closed,ca,cb,size⟩
  obtain ⟨f,g,d,ok⟩ := sheet.joint pair da db (fun i => if h.primary i then 1 else 0)
    (fun i => if h.primary i then 0 else 1)
  obtain ⟨t,L,R⟩ := h.merge f g
  refine ⟨t,inc.matches ?_⟩
  intro u
  refine ⟨d u,step (d u),?_⟩
  obtain ⟨w,v⟩ := ok u
  have eq (a b : F2) (e : a + b = 0) : a = b :=
    add_right_cancel (e.trans (zmod2_add_self _).symm)
  cases e : h.primary u <;>
    simp only [Chart.single,Chart.double,e,Bool.false_eq_true,ite_true,ite_false,L,R] at *
  · exact ⟨(f2_add_eq_one_iff_ne _ _).mp v,eq _ _ w⟩
  exact ⟨(f2_add_eq_one_iff_ne _ _).mp w,eq _ _ v⟩

end
end FourColor.HexTurn
