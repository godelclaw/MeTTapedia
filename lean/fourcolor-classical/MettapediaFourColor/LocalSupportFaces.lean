import MettapediaFourColor.LocalSupportDouble
import MettapediaFourColor.LocalPortFloodDivide
import MettapediaFourColor.LocalPortFloodTriangle

/-!
# Two binary systems are always supplied by the actual incident faces
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Support
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

attribute [local instance] Classical.propDecidable
open Region.Cut
variable {V : Type} {G F H M : SimpleGraph V} {S : V → Prop} {i j : V}

open Port.Height.Flood

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (D : Data G)
  (sph : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry G)
  (five : CyclicallyFiveEdgeConnected G)

/-- The boundary of one chosen face, represented in the first bit. -/
def rimBit (u : Face D) : Sym2 V → Ink :=
  Clock.diff (Cap.side D (fun v => if v = u then (1, 0) else 0))

theorem rim_read (u : Face D) (d : G.Dart) :
    rimBit D u d.edge =
      (if left D d = u then (1, 0) else 0) + (if left D d.symm = u then (1, 0) else 0) :=
  diff_at D _ d

include sph g in
theorem rim_cross (d : G.Dart) (p : Partner G F H d.fst d.snd) :
    Crossing G F H (rimBit D (left D d)) := by
  refine ⟨conservation D sph g _,?_,?_⟩
  · intro i j e
    let a : G.Dart := ⟨(i,j),e⟩
    change Bit (1, 0) (rimBit D (left D d) a.edge)
    rw [rim_read]
    split <;> split <;> unfold Bit <;> decide
  intro i j f h
  have ne : left D d.symm ≠ left D d :=
    (BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sph d).symm
  rw [(p.shared _ _).mp ⟨f,h⟩]
  change rimBit D (left D d) d.edge = _
  rw [rim_read,ite_eq_left rfl,ite_eq_right ne,add_zero]

include sph g five in
theorem rim_joint (d : G.Dart) (p : Partner G F H d.fst d.snd) :
    Joint G F H (rimBit D (left D d)) (rimBit D (left D d.symm)) := by
  refine ⟨rim_cross D sph g d p,rim_cross D sph g d.symm p.rev,?_⟩
  intro i j e
  let a : G.Dart := ⟨(i,j),e.1⟩
  have neq : left D d ≠ left D d.symm :=
    BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sph d
  have hit {u} (h : rimBit D u a.edge ≠ 0) : left D a = u ∨ left D a.symm = u := by
    by_contra! no
    rw [rim_read,ite_eq_right no.1,ite_eq_right no.2,zero_add] at h
    exact h rfl
  change rimBit D (left D d) a.edge = 0 ∨ rimBit D (left D d.symm) a.edge = 0
  by_contra! bad
  have uniq := unique_edges D sph g five
  apply e.2
  change (F ⊔ H).Adj a.fst a.snd
  rcases hit bad.1 with h|h <;> rcases hit bad.2 with t|t
  · exact False.elim (neq (h.symm.trans t))
  · rw [wire_inj D sph uniq a d h t]
    exact .inl p.mark.1
  · rw [wire_inj D sph uniq a d.symm t h]
    exact .inl p.mark.1.symm
  exact False.elim (neq (h.symm.trans t))

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Support
