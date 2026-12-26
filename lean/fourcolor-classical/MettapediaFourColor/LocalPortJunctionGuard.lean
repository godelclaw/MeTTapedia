import MettapediaFourColor.LocalPortJunctionReserve

/-!
# Completing the first part after guarding the junctions

Lists describe allowable corners in each pentagon triangle.
Corners already in the first part can also be listed.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Layer.Bend LowFaces
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

variable {S A : Face D → Prop} {a c k : Face D → F2}

open Corners
variable {C : Tile (lows D) → Finset (Face D)} {pick : Tile (lows D) → Face D}

structure Guard (D : Data G) (A S : Face D → Prop) (a : Face D → F2)
    (C : Tile (lows D) → Finset (Face D)) : Prop where
  low : ∀ i, ¬ A i → ¬ S i → small D i
  covered : ∀ l : G.Dart, ¬ A (left D l) → ¬ A (outer D l) → ¬ A (outer D (advance D l)) →
    small D (left D l) ∧ small D (outer D l) ∧ small D (outer D (advance D l))
  proper : OnPart (dualGraph D) A a
  offers : Corners.Fits C
  available : ∀ s, ∀ i ∈ C s, ∀ j, (dualGraph D).Adj i j → A j → a i ≠ a j

def added (A : Face D → Prop) (pick : Tile (lows D) → Face D) (i : Face D) :=
  A i ∨ ∃ s, pick s = i

theorem after_pick (h : Guard D A S a C) (ok : Corners.Choice C pick) :
    OnPart (dualGraph D) (added A pick) a := by
  intro i j e r t
  rcases r with r|⟨s,rfl⟩ <;> rcases t with t|⟨u,rfl⟩
  · exact h.proper e r t
  · exact (h.available u _ (ok.1 u) _ e.symm r).symm
  · exact h.available s _ (ok.1 s) _ e t
  exact False.elim (ok.2 s u (fun eq => e.ne (congrArg pick eq))
    ⟨e,pentagonal (h.offers _ (ok.1 s)),pentagonal (h.offers _ (ok.1 u))⟩)

include sphere g in
theorem covered (h : Guard D A S a C) (ok : Corners.Choice C pick) :
    Frame D (added A pick) S a := by
  refine ⟨fun i u => h.low i (fun v => u (.inl v)),?_,after_pick h ok⟩
  intro l off1 off2
  by_contra off3
  obtain ⟨u,v,w⟩ := h.covered l (fun s => off1 (.inl s))
    (fun s => off2 (.inl s)) (fun s => off3 (.inl s))
  have adj := link sphere (advance D l)
  rw [advance_left] at adj
  let s : Tile (lows D) :=
    ⟨{left D l,outer D l,outer D (advance D l)},SimpleGraph.is3Clique_triple_iff.mpr
      ⟨⟨link sphere l,u,v⟩,⟨adj,u,w⟩,⟨consecutive sphere g l,v,w⟩⟩⟩
  have hx := h.offers _ (ok.1 s)
  simp only [s,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with r|r|r
  · exact off1 (.inr ⟨_,r⟩)
  · exact off2 (.inr ⟨_,r⟩)
  exact off3 (.inr ⟨_,r⟩)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
