import MettapediaFourColor.LocalPortFloodPaired

/-!
# The remaining pentagons need three different neighbours at distance two
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Wheel
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable
  [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R)


def TripleTwo (H : SimpleGraph W) [H.LocallyFinite] (p : W) :=
  ∃ x y z, AtTwo H p x ∧ AtTwo H p y ∧ AtTwo H p z ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z

private theorem three_on_five (f : Fin 5 → Prop)
    (cover : ∀ i, ¬f i ∨ ¬f (i+1)) :
    ∃ i j k, ¬f i ∧ ¬f j ∧ ¬f k ∧ i ≠ j ∧ j ≠ k ∧ i ≠ k := by
  let b : Fin 5 → Bool := fun i => decide (f i)
  have pick : ∀ w : Fin 5 → Bool, (∀ i, w i = false ∨ w (i+1) = false) →
      ∃ i j k, w i = false ∧ w j = false ∧ w k = false ∧ i ≠ j ∧ j ≠ k ∧ i ≠ k := by
    decide +kernel
  simpa only [b,decide_eq_false_iff_not] using pick b (by simpa only [b,decide_eq_false_iff_not])

include geo in
theorem triple_two {p : W} (iso : Isolated H p) (locked : ¬FreeCorner H p)
    (unique : ¬Paired H p) : TripleTwo H p := by
  obtain ⟨t,a⟩ := (degree_pos_iff_exists_adj (G := H) (v := p)).mp (by rw [iso.1]; decide)
  let d : H.Dart := ⟨(p,t),a⟩
  let ray := fun i : Index 0 => petal R d i
  have adj (i) : H.Adj p (ray i) := petal_adjacent R d i
  have covered (i) : ¬Plain H p (ray i) ∨ ¬Plain H p (ray (i+1)) := by
    have e := (petal_edge_iff R d geo.cyclic (n := 0) iso.1 geo.triangular
      geo.triangle_facial i (i+1)).mpr (.inl rfl)
    exact or_iff_not_imp_left.mpr fun h b => locked ⟨_,_,adj i,adj _,e,not_not.mp h,b⟩
  obtain ⟨i,j,k,l,m,n,ij,jk,ik⟩ := three_on_five (fun i => Plain H p (ray i)) covered
  obtain ⟨x,u,ex⟩ := blocked_witness iso (adj i) l
  obtain ⟨y,v,ey⟩ := blocked_witness iso (adj j) m
  obtain ⟨z,w,ez⟩ := blocked_witness iso (adj k) n
  have diff {r s : Index 0} (rs : r ≠ s) {b c} (h : AtTwo H p b)
      (e : H.Adj (ray r) b) (f : H.Adj (ray s) c) : b ≠ c := by
    rintro rfl
    exact unique ⟨_,h,_,_,adj r,e,adj s,f,
      (petal_injective R d geo.cyclic (n := 0) iso.1).ne rs⟩
  exact ⟨x,y,z,u,v,w,diff ij u ex ey,diff jk v ey ez,diff ik u ex ez⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
