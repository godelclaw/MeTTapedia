import MettapediaFourColor.LocalPortSpreadGain

/-!
# Each dual edge lies next to an old vertex
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Sheets
open Fence FourColor.Augment.Local.Port.Dual
open Dual.Moment.Chamber.LowFaces Dual.Moment.Chamber.SideBit
open SimpleGraphDartRotation GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry G)
  {p : V → F2} {d e : G.Dart} {i : F2} {x y z : Face D}
  {A : Face D → Prop}

def near (D : Data G) (x y : Face D) := x = y ∨ (dualGraph D).Adj x y

include sphere g

theorem no_three (h : Pattern D A) (d : G.Dart) (a : clear D A d)
    (b : clear D A (advance D d)) : ¬clear D A (advance D (advance D d)) := by
  intro c
  obtain ⟨p,u⟩ := phase sphere h
  obtain ⟨m,k⟩ := local_pair h.runs u a.1 (p d.fst)
  have f := k d rfl a rfl
  have j := k _ (advance_left d) b (u.equal a (.inr rfl))
  have l := k _ ((advance_left _).trans (advance_left d)) c
    ((u.equal b (.inr rfl)).trans (u.equal a (.inr rfl)))
  have diff (n : G.Dart) : n ≠ advance D n :=
    fun e => n.adj.ne ((congrArg (fun q : G.Dart => q.fst) e).trans (Dual.ends n).1)
  have apart : d ≠ advance D (advance D d) := by
    intro e
    have eq := (congrArg (fun q : G.Dart => q.fst) e).trans (Dual.ends (advance D d)).1
    rw [(Dual.ends d).2] at eq
    exact (around_rho D sphere g).away d.adj.symm eq.symm
  have d₁ := diff d
  have d₂ := diff (advance D d)
  unfold run at f j l
  grind

theorem corner (d : G.Dart) :
    (dualGraph D).Adj (left D d) (outer D (advance D d)) ∧
    (dualGraph D).Adj (outer D d) (outer D (advance D d)) := by
  constructor
  · rw [← advance_left (D := D) d]
    exact Dual.Moment.Chamber.SideBit.link sphere _
  rw [← beside,← behind sphere g d]
  exact (Dual.Moment.Chamber.SideBit.link sphere _).symm

theorem common (h : Pattern D A) (d : G.Dart) :
    ∃ z, A z ∧ near D (left D d) z ∧ near D (outer D d) z := by
  by_cases a : A (left D d)
  · exact ⟨_,a,.inl rfl,.inr (Dual.Moment.Chamber.SideBit.link sphere d).symm⟩
  by_cases b : A (outer D d)
  · exact ⟨_,b,.inr (Dual.Moment.Chamber.SideBit.link sphere d),.inl rfl⟩
  by_cases c : A (outer D (advance D d))
  · exact ⟨_,c,.inr (corner sphere g d).1,.inr (corner sphere g d).2⟩
  let e := D.toRotationSystem.phi.symm d
  have eq : advance D e = d := Equiv.apply_symm_apply _ _
  have s := Dual.Moment.Chamber.Layer.Bend.preceding sphere g e
  rw [eq] at s
  refine ⟨_,?_,.inr (corner sphere g d.symm).2,.inr (corner sphere g d.symm).1⟩
  rw [s]
  by_contra n
  have t := advance_left (D := D) e
  rw [eq] at t
  have z := no_three sphere g h e ⟨t ▸ a,n⟩
  rw [eq] at z
  exact z ⟨a,b⟩ ⟨(advance_left d).symm ▸ a,c⟩

end Sheets

end
end FourColor.Augment.Local.Port.Height
