import MettapediaFourColor.LocalPortSpreadGrid

/-!
# Read two short runs of unmarked neighbours directly on each face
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

def clear (D : Data G) (A : Face D → Prop) (d : G.Dart) :=
  ¬A (left D d) ∧ ¬A (outer D d)

def run (D : Data G) (d e : G.Dart) := e = d ∨ e = advance D d

def ShortRuns (D : Data G) (A : Face D → Prop) :=
  ∀ x, ¬A x → ∃ d t e, clear D A d ∧ run D d t ∧ clear D A t ∧
    ¬clear D A (advance D t) ∧ e = advance D (advance D t) ∧ clear D A e ∧
    ∀ m : G.Dart, left D m = x → clear D A m → run D d m ∨ run D e m

def PhaseTag (D : Data G) (A : Face D → Prop) (p : V → F2) :=
  ∀ d : G.Dart, clear D A d ↔ p d.fst = p d.snd

structure Pattern (D : Data G) (A : Face D → Prop) : Prop where
  separate : ∀ d : G.Dart, A (left D d) → ¬A (outer D d)
  parity : EvenRest D (G \ Junction.traceEdges D A)
  runs : ShortRuns D A

include sphere in
theorem phase (u : Pattern D A) : ∃ p, PhaseTag D A p := by
  obtain ⟨p,h⟩ := assign sphere sdiff_le u.parity
  refine ⟨p,fun d => ?_⟩
  have e : (req G p).Adj d.fst d.snd ↔
      (G \ Junction.traceEdges D A).Adj d.fst d.snd := by rw [h]
  change G.Adj _ _ ∧ p _ = p _ ↔ G.Adj _ _ ∧ ¬_ at e
  rw [and_iff_right d.adj,and_iff_right d.adj,Junction.outside d] at e
  exact e.symm

theorem PhaseTag.equal (u : PhaseTag D A p) (a : clear D A d) (r : run D d e) :
    p e.fst = p d.fst := by
  rcases r with rfl|rfl
  · rfl
  rw [(Dual.ends d).1,(u d).mp a]

theorem local_pair (h : ShortRuns D A) (u : PhaseTag D A p) (b : ¬A x) (i : F2) :
    ∃ d, ∀ e : G.Dart, left D e = x → clear D A e → p e.fst = i → run D d e := by
  obtain ⟨d,t,e,a,r,c,n,rfl,gap,all⟩ := h x b
  have step : p (advance D t).fst = p d.fst := (u.equal c (.inr rfl)).trans (u.equal a r)
  have diff : p d.fst ≠ p (advance D (advance D t)).fst := by
    rw [← step,(Dual.ends (advance D t)).1]
    exact mt (u _).mpr n
  by_cases same : p d.fst = i
  · refine ⟨d,fun e l v s => (all e l v).resolve_right fun q => diff ?_⟩
    exact same.trans (s.symm.trans (u.equal gap q))
  exact ⟨_,fun e l v s => (all e l v).resolve_left fun q => same ((u.equal a q).symm.trans s)⟩

end Sheets

end
end FourColor.Augment.Local.Port.Height
