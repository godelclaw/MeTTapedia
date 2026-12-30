import MettapediaFourColor.LocalPortSpinTree

/-!
# Each turn is one connected switch through every band
-/
namespace FourColor.Augment.Local.Port.Vertex.Spin
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Cube Loom

variable {n : ℕ} {H : SimpleGraph (Point n)}

def Along (H : SimpleGraph (Point n)) (i : Fin 4) (x : Point n) :=
  (Vertex.chains H (before i) (change i)).Reachable (foot (rowAt i 0)) x

theorem in_base (h : Bounds H) {i : Fin 4} {x : Base} (m : face i x ≠ nextFace i x) :
    Along H i (foot x) := by
  refine (h.on_base i).grow (grow_on_base i) ?_ (base_nodes i x m)
  intro j hj
  rw [List.mem_singleton.mp hj]

theorem in_band (h : Bounds H) {i : Fin 4} (k : Fin n)
    (link : ∀ a, face i (baseEnd a) ≠ nextFace i (baseEnd a) →
      Along H i (seam k.castSucc a)) {x : Cellar} (m : segment i x ≠ nextSegment i x) :
    Along H i (tile k x) := by
  rw [← at_later]
  refine (h.on_band i k).grow (grow_on_band i) ?_ (.inr (band_nodes _ _ m))
  intro j e
  obtain ⟨a,rfl,t⟩ := grew_here _ _ e
  rw [at_start]
  exact link _ t

theorem in_seam (h : Bounds H) (i : Fin 4) (k : Fin (n + 1)) (x : Seam)
    (m : face i (baseEnd x) ≠ nextFace i (baseEnd x)) :
    Along H i (seam k x) := by
  induction k using Fin.induction generalizing x with
  | zero => exact in_base h m
  | succ k ih =>
    rw [seam_next]
    exact in_band h k ih (i := i) (by rwa [← joined i,← next_joined i])

theorem along (h : Bounds H) (i : Fin 4) (x : Point n) (m : before i x ≠ after i x) :
    Along H i x := by
  rcases x with _|x
  · exact (m rfl).elim
  rcases x with x|⟨k,x⟩
  · exact in_base h m
  · exact in_band h k (in_seam h i k.castSucc) m

theorem active : ∀ i, face i (rowAt i 0) ≠ nextFace i (rowAt i 0) := by decide +kernel

theorem single (h : Bounds H) (i : Fin 4) : Vertex.Step H (before i) (after i) :=
  ⟨_,(round h i).1,_,one_component (proper h i) (round h i) (x := foot (rowAt i 0))
    (active i) (along h i)⟩

end
end FourColor.Augment.Local.Port.Vertex.Spin
