import MettapediaFourColor.NativeBandCells
import Mathlib.Data.Fintype.Perm

/-!
# Whole-cap colour permutations do not suffice for one-row extension

Nine actual boundary observations block every shared permutation of four
colours. Both cap permutations may be chosen independently: normalizing the
left one leaves exactly the relative permutation already obstructed.
The native consumer uses actual edges of the middle band row. This concerns
the prescribed boundary field, not colourability of the source itself or
arbitrary Kempe changes within a cap.
-/
namespace FourColor.ThinBandPaletteObstruction
open SimpleGraph Equiv

structure Pattern where
  left₀ : Fin 4
  left₁ : Fin 4
  right₀ : Fin 4
  right₁ : Fin 4
  deriving DecidableEq

def profile : Fin 9 → Pattern := ![
  ⟨0,3,1,2⟩, ⟨1,0,3,2⟩, ⟨3,0,1,0⟩,
  ⟨2,0,1,0⟩, ⟨1,0,3,0⟩, ⟨1,0,2,0⟩,
  ⟨0,2,1,3⟩, ⟨0,2,1,2⟩, ⟨1,2,0,2⟩]

def Blocks (p : Perm (Fin 4)) (j : Fin 9) : Prop := ∀ a : Fin 4,
  a = (profile j).left₀ ∨ a = (profile j).left₁ ∨
    a = p (profile j).right₀ ∨ a = p (profile j).right₁

instance (p : Perm (Fin 4)) (j : Fin 9) : Decidable (Blocks p j) := by
  unfold Blocks
  infer_instance

theorem palette_cover : ∀ p : Perm (Fin 4), ∃ j, Blocks p j := by
  decide +kernel

variable {V : Type*} {G : SimpleGraph V}
  (centre left₀ left₁ right₀ right₁ : Fin 9 → V)
  (edge₀ : ∀ j, G.Adj (centre j) (left₀ j))
  (edge₁ : ∀ j, G.Adj (centre j) (left₁ j))
  (edge₂ : ∀ j, G.Adj (centre j) (right₀ j))
  (edge₃ : ∀ j, G.Adj (centre j) (right₁ j))

include edge₀ edge₁ edge₂ edge₃ in
theorem no_relative_extension (C : G.Coloring (Fin 4)) (p : Perm (Fin 4))
    (a : ∀ j, C (left₀ j) = (profile j).left₀)
    (b : ∀ j, C (left₁ j) = (profile j).left₁)
    (c : ∀ j, C (right₀ j) = p (profile j).right₀)
    (d : ∀ j, C (right₁ j) = p (profile j).right₁) : False := by
  obtain ⟨j,cover⟩ := palette_cover p
  rcases cover (C (centre j)) with same | same | same | same
  · exact C.valid (edge₀ j) (same.trans (a j).symm)
  · exact C.valid (edge₁ j) (same.trans (b j).symm)
  · exact C.valid (edge₂ j) (same.trans (c j).symm)
  · exact C.valid (edge₃ j) (same.trans (d j).symm)

include edge₀ edge₁ edge₂ edge₃ in
theorem no_independent_cap_permutations (C : G.Coloring (Fin 4))
    (left right : Perm (Fin 4))
    (a : ∀ j, C (left₀ j) = left (profile j).left₀)
    (b : ∀ j, C (left₁ j) = left (profile j).left₁)
    (c : ∀ j, C (right₀ j) = right (profile j).right₀)
    (d : ∀ j, C (right₁ j) = right (profile j).right₁) : False := by
  let normalized : G.Coloring (Fin 4) := .mk (fun v => left.symm (C v))
    (fun edge same => C.valid edge (left.symm.injective same))
  apply no_relative_extension centre left₀ left₁ right₀ right₁ edge₀ edge₁ edge₂ edge₃
    normalized (left.symm * right)
  · intro j
    change left.symm (C (left₀ j)) = _
    rw [a,left.symm_apply_apply]
  · intro j
    change left.symm (C (left₁ j)) = _
    rw [b,left.symm_apply_apply]
  · intro j
    change left.symm (C (right₀ j)) = _
    rw [c]
    rfl
  · intro j
    change left.symm (C (right₁ j)) = _
    rw [d]
    rfl

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open CylinderDarts BandStarGeometry

theorem native_no_extension {I : Type*} [Fintype V] [DecidableEq V]
    [Fintype I] [DecidableEq I] {rotation : Data G} {step : Perm I}
    (s : NativeBandCells.Cells G rotation step 1) (noFixed : ∀ i, step i ≠ i)
    (sites : Fin 9 → I) (C : G.Coloring (Fin 4)) (left right : Perm (Fin 4))
    (a : ∀ j, C (s.hom (below 1 0,sites j)) = left (profile j).left₀)
    (b : ∀ j, C (s.hom (below 1 0,step (sites j))) = left (profile j).left₁)
    (c : ∀ j, C (s.hom (above 1 0,sites j)) = right (profile j).right₀)
    (d : ∀ j, C (s.hom (above 1 0,step.symm (sites j))) = right (profile j).right₁) :
    False := by
  apply no_independent_cap_permutations
    (fun j => s.hom (middle 1 0,sites j))
    (fun j => s.hom (below 1 0,sites j))
    (fun j => s.hom (below 1 0,step (sites j)))
    (fun j => s.hom (above 1 0,sites j))
    (fun j => s.hom (above 1 0,step.symm (sites j)))
    (fun j => s.hom.map_rel (adjacent step 1 noFixed 0 (sites j) 4))
    (fun j => s.hom.map_rel (adjacent step 1 noFixed 0 (sites j) 5))
    (fun j => s.hom.map_rel (adjacent step 1 noFixed 0 (sites j) 1))
    (fun j => s.hom.map_rel (adjacent step 1 noFixed 0 (sites j) 2)) C left right a b c d

end FourColor.ThinBandPaletteObstruction
