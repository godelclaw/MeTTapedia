import MettapediaFourColor.LocalPortFloodFlanks

/-!
# Exclude an extra appearance of the common colour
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

variable {n k : ℕ} [NeZero k] {L : Layout n k}
  [Fintype W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) (d : H.Dart)
  (deg : H.degree d.fst = n + 5)
  (s : ∀ i : Index n, H.degree (petal R d (-i)) = L.width i + 4)
  (ord : L.Ordered)
variable {B : Set (Index n)} {T : Fin k → Prop}

variable {r : Index n} {a x b : Fin k}

theorem exact_field (pl : Disks H) (low : ∀ i, H.degree (L.z geo d deg s ord i) ≤ 6)
    (link : Linked H (Support (Wheel.core H d.fst) (L.z geo d deg s ord) T))
    (p : Gap L T r a x b)
    (old : Holds H (Support (Wheel.core H d.fst) (L.z geo d deg s ord) T)
      (Ports (Wheel.core H d.fst)) q) :
    ∃ f, Holds H (Support (Wheel.core H d.fst) (L.z geo d deg s ord) T)
      (Ports (Wheel.core H d.fst)) f ∧ ∃ c, ∀ i, f (L.z geo d deg s ord i) = c ↔ T i := by
  classical
  let z := L.z geo d deg s ord
  let v := petal R d (-r)
  let Y := Ports (Wheel.core H d.fst)
  let S := Support (Wheel.core H d.fst) z T
  have B := band geo d deg s ord
  have pin : v ∈ S := .inl (.inr (petal_adjacent R d (-r)))
  have only (i) (t : i ∈ Y) (e : H.Adj v i) : i = z a ∨ i = z x ∨ i = z b := by
    obtain ⟨j,rfl⟩ := L.seen geo d deg s ord r e (port_iff.mp t)
    exact (p.span _ ⟨j,rfl⟩).imp (congrArg z) (Or.imp (congrArg z) (congrArg z))
  obtain ⟨f,w⟩ := close_gap pl link old pin (flanked geo d deg s ord low p.left)
    (flanked geo d deg s ord low p.right) (B.inj.ne p.diff) (B.edge p.ax) (B.edge p.bx)
    (mt B.pinned.mp p.open_at) (low _) only
  have sub : Y ⊆ insert v Y := Finset.subset_insert _ _
  have mem (i) : z i ∈ insert v Y := sub (port_iff.mpr (B.outer i))
  refine ⟨f,⟨fun _ _ e l r => w.1 e (sub l) (sub r),w.2⟩,f v,fun i =>
    ⟨?_,fun h => w.2 (B.pinned.mpr h) pin⟩⟩
  intro eq
  by_contra no
  rcases p.exact_marks i no with h|⟨j,m,e⟩
  · exact w.1 (joined geo d deg s ord h).symm (mem i) (Finset.mem_insert_self _ _) eq
  exact w.1 (B.edge e) (mem i) (mem j) (eq.trans (w.2 pin (B.pinned.mpr m)))

end Flood

end
end FourColor.Augment.Local.Port.Height
