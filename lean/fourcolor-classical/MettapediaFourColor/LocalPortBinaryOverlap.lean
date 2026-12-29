import MettapediaFourColor.LocalPortBinaryLift
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# The exact three-round test is bipartiteness of an edge union
-/
namespace FourColor.Augment.Local.Port.Vertex.Binary
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

theorem together :
    (graph H X ⊔ graph H Y).IsBipartite ↔ Chain H 1 X Y := by
  constructor
  · rintro ⟨col⟩
    refine ⟨fun i => col i,fun i j e h => col.valid (.inl ⟨e,h⟩),?_⟩
    change Fits H _ Y
    exact Fits.symm (fun i j e h => col.valid (.inr ⟨e,h⟩))
  rintro ⟨t,l,r⟩
  have u := Fits.symm (show Fits H t Y from r)
  refine ⟨fun i => t i,?_⟩
  rintro x y (⟨a,b⟩|⟨a,b⟩)
  · exact l a b
  exact u a b

def Shared (H : SimpleGraph W) (p q : W → Ink) :=
  ∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ (chains H p a ⊔ chains H q b).IsBipartite

theorem shared_iff (ok : Vertex.Proper H p) (finish : Vertex.Proper H q) :
    Shared H p q ↔ Span H 1 p q := by
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    rw [Trail.layer ok ha,Trail.layer finish hb] at h
    exact ⟨a,b,ha,hb,together.mp h⟩
  rintro ⟨a,b,ha,hb,h⟩
  refine ⟨a,b,ha,hb,?_⟩
  rw [Trail.layer ok ha,Trail.layer finish hb]
  exact together.mpr h

theorem three_iff (ok : Vertex.Proper H p) (finish : Vertex.Proper H q) :
    Rounds H 3 p q ↔ Shared H p q :=
  (exact_steps (n := 0) ok finish).trans (shared_iff ok finish).symm

theorem beyond (ok : Vertex.Proper H p) (finish : Vertex.Proper H q) :
    ¬ Rounds H 3 p q ↔ ∀ a b, a ≠ 0 → b ≠ 0 →
      ∃ i, ∃ t : (chains H p a ⊔ chains H q b).Walk i i, Odd t.length := by
  rw [three_iff ok finish,Shared]
  simp only [isBipartite_iff_forall_walk_even_length,not_exists,not_and,not_forall,
    Nat.not_even_iff_odd]

end
end FourColor.Augment.Local.Port.Vertex.Binary
