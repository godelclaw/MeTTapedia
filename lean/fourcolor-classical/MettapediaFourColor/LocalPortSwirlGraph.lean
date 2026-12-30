import MettapediaFourColor.LocalPortSwirlEdges
import MettapediaFourColor.LocalPortSpinPull

/-!
# All choices between the two edge sets
-/
namespace FourColor.Augment.Local.Port.Vertex.Swirl
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Tally Tally.Triad

open Cube Loom
open Spin (wire Stable pull Solitary)
open Port.Dual Binary.Restore
variable {H : SimpleGraph Pt} {u v : Pt} {p q : Pt → Ink}

structure Bounds (H : SimpleGraph Pt) : Prop where
  lower : ∀ ⦃u v⦄, wire core u v → H.Adj u v
  upper : ∀ ⦃u v⦄, H.Adj u v → wire core u v ∨ wire options u v

def source : SimpleGraph Pt where
  Adj i j := i ≠ j ∧ (wire core i j ∨ wire chosen i j ∨ (i = 0 ∧ Rim j) ∨ (j = 0 ∧ Rim i))
  symm := by
    constructor
    intro i j h
    exact ⟨h.1.symm,h.2.imp Or.symm (fun e => e.imp Or.symm Or.symm)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem clear_edge {E : Edges Pt} (inc : ∀ e ∈ E, e ∈ core ++ options) (h : wire E u v) :
    u ≠ v ∧ u ≠ 0 ∧ v ≠ 0 := by
  rcases h with e|e
  · exact distinct _ (inc _ e)
  obtain ⟨x,y,z⟩ := distinct _ (inc _ e)
  exact ⟨x.symm,z,y⟩

theorem limits : Bounds (holeAt source 0) := by
  constructor
  · intro i j h
    obtain ⟨ne,a,b⟩ := clear_edge (fun _ m => List.mem_append_left _ m) h
    exact ⟨a,b,ne,.inl h⟩
  rintro i j ⟨a,b,_,h|h|⟨rfl,_⟩|⟨rfl,_⟩⟩
  · exact .inl h
  · exact .inr (h.elim (fun t => allows _ t) (fun t => (allows _ t).symm))
  · exact (a rfl).elim
  · exact (b rfl).elim

theorem rotated {E : Edges Pt} {r : Equiv.Perm Pt} (s : Stable r E)
    (e : wire E u v) : wire E (r u) (r v) := e.imp (s _) (s _)

theorem Bounds.move (h : Bounds H) (r : Equiv.Perm Pt)
    (f : Stable r core) (b : Stable r.symm core) (o : Stable r.symm options) :
    Bounds (pull r H) := by
  refine ⟨fun _ _ m => h.lower (rotated f m),?_⟩
  intro i j e
  have t := h.upper (show H.Adj (r i) (r j) from e)
  simpa only [Equiv.symm_apply_apply] using t.imp (rotated b) (rotated o)

theorem Bounds.forward (h : Bounds H) : Bounds (pull shift H) :=
  h.move _ stable_core (stable_core.back period) (stable_options.back period)

theorem Bounds.backward (h : Bounds H) : Bounds (pull shift.symm H) :=
  h.move _ (stable_core.back period) stable_core stable_options


end
end FourColor.Augment.Local.Port.Vertex.Swirl
