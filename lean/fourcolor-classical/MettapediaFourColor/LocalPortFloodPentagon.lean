import MettapediaFourColor.LocalPortFloodSupply
import MettapediaFourColor.LocalPortShort
import MettapediaFourColor.LocalPortDeploy

/-!
# Why an extra exterior connection would require a five-cycle centre
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open SimpleGraphDartRotation
variable [H.LocallyFinite] {R : Data H}

theorem square (d : WheelGeometricDomain.Data R) : Square H :=
  fun _ _ _ _ => d.four_cycle_chord _ _ _ _

omit [H.LocallyFinite] in
private def pentagon (x y b t a : W)
    (diff : x ≠ y ∧ x ≠ b ∧ x ≠ t ∧ x ≠ a ∧ y ≠ b ∧ y ≠ t ∧ y ≠ a ∧
      b ≠ t ∧ b ≠ a ∧ t ≠ a)
    (edges : H.Adj x y ∧ H.Adj y b ∧ H.Adj b t ∧ H.Adj t a ∧ H.Adj a x)
    (bare : ¬H.Adj x b ∧ ¬H.Adj x t ∧ ¬H.Adj y t ∧ ¬H.Adj y a ∧ ¬H.Adj b a) :
    cycleGraph 5 ↪g H := by
  obtain ⟨xy,xb,xt,xa,yb,yt,ya,bt,ba,ta⟩ := diff
  obtain ⟨p,q,r,s,u⟩ := edges
  obtain ⟨m,n,l,w,h⟩ := bare
  let z : Fin 5 → W := ![x,y,b,t,a]
  refine { toFun := z, inj' := ?_, map_rel_iff' := ?_ }
  · intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [z]
  intro i j
  fin_cases i <;> fin_cases j <;> simp_all +decide [z,adj_comm]

theorem across (d : WheelGeometricDomain.Data R) : Across H := by
  intro r s a b v e f g j k rv sv ab far rb sa
  have sq := square d
  by_cases u : H.Adj r v
  · have q := (sq f.symm u k.symm g.symm sv (fun t => far (t ▸ e.symm))).resolve_right rb
    exact ⟨v,u,q,j,k⟩
  have n : ¬H.Adj s v := by
    intro w
    exact u ((sq f w j.symm e.symm rv (fun t => far (t ▸ g))).resolve_right sa)
  let C := pentagon r s b v a
    ⟨f.ne,fun t => far (t ▸ e.symm),rv,e.ne,g.ne,sv,fun t => far (t ▸ g),k.ne,
      Ne.symm ab,j.ne.symm⟩ ⟨f,g,k,j.symm,e.symm⟩ ⟨rb,u,n,sa,fun t => far t.symm⟩
  obtain ⟨x,_,all⟩ := d.five_filling C
  exact ⟨x,(all 0).symm,(all 1).symm,(all 4).symm,(all 2).symm⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
