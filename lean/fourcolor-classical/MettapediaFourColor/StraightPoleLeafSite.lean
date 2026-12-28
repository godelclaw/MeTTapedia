import MettapediaFourColor.StraightPoleLeafGap

/-!
# Bound all claims at a single occupied position
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open Port.Dual.Moment Fin.NatCast

open EndCount

namespace LeafPay

include geo in
theorem rim_price (quiet : QuietWings G) (da : G.degree a = 7) (ap : G.Adj a p)
    (left : Across G p a c y) (ax : G.Adj a x) (yx : G.Adj y x)
    (right : Across G p a b t) (au : G.Adj a u) (tu : G.Adj t u) (cb : c ≠ b) :
    pay G p a ≤ price (tag G x) (tag G y) (tag G c) (tag G p) (tag G b)
      (tag G t) (tag G u) := by
  let _ := Fintype.ofFinite W
  unfold pay
  split
  case isFalse => exact Nat.zero_le _
  next hp =>
    have dp := hp.1
    apply Finset.sup_le
    intro n hn
    change n ≤ _
    have pair := fun {z} (az : G.Adj a z) (pz : G.Adj p z) =>
      two_facets geo ap left.edge left.near right.edge right.near cb az pz
    rcases (Finset.mem_filter.mp hn).2 with ⟨single,rfl⟩|⟨double,rfl⟩|⟨q,r,cross,dq,bill⟩
    · simp [price,tag,dp,single,single c left.near,single b right.near]
    · obtain ⟨v,w,pv,av,pw,aw,vw,dv,dw⟩ := double
      have hi := busy dp (show Bump G p a from ⟨v,pv,av,dv⟩)
      have flanks : G.degree c = 5 ∧ G.degree b = 5 := by
        rcases pair av pv with rfl|rfl <;> rcases pair aw pw with rfl|rfl <;>
          first | exact (vw rfl).elim | exact ⟨dv,dw⟩ | exact ⟨dw,dv⟩
      simp [price,hi,nonzero.mpr flanks.1,nonzero.mpr flanks.2]
    rcases pair cross.edge cross.near with he|he
    · subst q
      have eq := second_side geo left.edge ap left.near.symm cross.outer cross.far
        left.outer left.far cross.ne left.ne
      subst r
      rw [reverse]
      exact bill_price geo quiet da dp ap right.edge right.near cb.symm left ax yx dq bill _ _
    subst q
    have eq := second_side geo right.edge ap right.near.symm cross.outer cross.far
      right.outer right.far cross.ne right.ne
    subst r
    exact bill_price geo quiet da dp ap left.edge left.near cb right au tu dq bill _ _

end LeafPay

end
end FourColor.Augment.Local.Straight.Surround
