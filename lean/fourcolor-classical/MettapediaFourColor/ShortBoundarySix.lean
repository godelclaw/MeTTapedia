import MettapediaFourColor.ShortBoundaryShore

/-!
# The reduced sphere supplies internal six-connectivity in the cubic dual
-/
namespace FourColor.ShortBoundary

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open IntrinsicCliqueAtoms FourCycleDescent NativeTriangularDual
open GoertzelV24FaceBoundaryLinearAlgebra GoertzelV24OrbitFaceCycleSpaceEquality
open GoertzelV24PrimalCycleSpace

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)

local notation "R" => rotation.toRotationSystem

local notation "H" => graph rotation sphere
local instance sixAdj : DecidableRel (H).Adj := Classical.decRel _

theorem three {W : Type} [Fintype W] {K : SimpleGraph W}
    (P : W → Prop) (h : HasCycleOnSide K P) :
    3 ≤ (Finset.univ.filter P).card := by
  obtain ⟨x,_,p,c,q⟩ := h
  have inj : Function.Injective (fun i : Fin p.length => p.getVert i.val) := by
    intro i j e
    exact Fin.ext (c.getVert_injOn' (Nat.le_sub_one_of_lt i.isLt)
      (Nat.le_sub_one_of_lt j.isLt) e)
  have a := Finset.card_le_card_of_injOn (s := Finset.univ) (t := Finset.univ.filter P)
    (fun i : Fin p.length => p.getVert i.val)
    (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,q _ (p.getVert_mem_support _)⟩)
    inj.injOn
  simp only [Finset.card_univ,Fintype.card_fin] at a
  exact c.three_le_length.trans a

include sphere in
theorem six (core : Core G) (cap : Capped G) : CubicDualInternallySixConnected (H) := by
  constructor
  · intro cut
    have le := cut.card_le_four
    have small : budget cut.edgeCut.card < 3 := by unfold budget; split <;> omega
    rcases shore rotation sphere core cap cut.side cut.edgeCut cut.hcut_eq
      (le.trans (by decide)) with a|a
    · exact ((three _ cut.hinside_cycle).not_gt (a.trans_lt small)).elim
    have e : Finset.univ.filter (fun v => ¬ cut.side v) = Finset.univ.filter cut.compl.side := by
      ext; simp [SmallCyclicEdgeCut.compl]
    rw [e] at a
    exact ((three _ cut.compl.hinside_cycle).not_gt (a.trans_lt small)).elim
  intro cut
  have sm := shore rotation sphere core cap cut.side cut.edgeCut cut.hcut_eq cut.hcard_eq.le
  rw [cut.hcard_eq] at sm
  rcases sm with a|a
  · exact .inl a
  right
  have e : Finset.univ.filter (fun v => ¬ cut.side v) = exactCutVertexSide cut.compl := by
    ext; simp [ExactSizedCyclicEdgeCut.compl]
  rwa [← e]

end
end FourColor.ShortBoundary
