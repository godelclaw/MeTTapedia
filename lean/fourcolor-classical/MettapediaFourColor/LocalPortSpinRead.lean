import MettapediaFourColor.LocalPortSpinTrace
import MettapediaFourColor.LocalPortSpinProper

/-!
# Reading local paths as actual bichromatic connections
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

theorem Bounds.on_base (h : Bounds H) (i : Fin 4) :
    Draw H (before i) foot core (face i) := by
  refine ⟨rfl,?_⟩
  have t {x y : Base} (m : (x,y) ∈ core) : H.Adj (foot x) (foot y) := by
    have d := (field_checks i).1 _ (List.mem_append_left options m)
    refine h.1 ⟨fun a => d (congrArg (before i) a),?_⟩
    exact .inl (.inl ⟨(x,y),List.mem_append_left _ m,rfl,rfl⟩)
  exact fun _ _ e => e.elim t (fun m => (t m).symm)

theorem Bounds.on_band (h : Bounds H) (i : Fin 4) (k : Fin n) :
    Draw H (before i) (window k) strip (bandColour i) := by
  refine ⟨before_band i k,?_⟩
  have t {x y : Band} (m : (x,y) ∈ strip) : H.Adj (window k x) (window k y) := by
    have d := (field_checks i).2.1 _ m
    rw [← before_band i k] at d
    refine h.1 ⟨fun a => d (congrArg (before i) a),?_⟩
    exact .inl (.inr (.inl ⟨k,(x,y),m,rfl,rfl⟩))
  exact fun _ _ e => e.elim t (fun m => (t m).symm)

theorem Bounds.on_cap (h : Bounds H) (x : Seam) : H.Adj (seam (Fin.last n) x) pole := by
  have d : seam (Fin.last n) x ≠ pole := by
    intro e
    have j := seam_colour 0 (Fin.last n) x
    rw [e] at j
    exact (field_checks 0).2.2 x j.symm
  exact h.1 ⟨d,.inl (.inr (.inr ⟨x,rfl,rfl⟩))⟩

def rowAt (j : Fin 4) (i : Fin 5) : Base := lip (i + 3 * Fin.ofNat 5 j.val)
def change (j : Fin 4) := face j (rowAt j 0) + face j (rowAt j 3)

theorem base_shift : ∀ i, change i ≠ 0 ∧
    ∀ x, face i x = nextFace i x ∨ face i x + change i = nextFace i x := by decide +kernel

theorem band_shift : ∀ i x,
    segment i x = nextSegment i x ∨ segment i x + change i = nextSegment i x := by
  decide +kernel

theorem round (h : Bounds H) (i : Fin 4) :
    Phase H (before i) (after i) (change i) := by
  refine ⟨(base_shift i).1,proper_after h i,?_⟩
  rintro (_|x)
  · exact .inl rfl
  rcases x with x|⟨j,x⟩
  · exact (base_shift i).2 x
  · exact band_shift i x

end
end FourColor.Augment.Local.Port.Vertex.Spin
