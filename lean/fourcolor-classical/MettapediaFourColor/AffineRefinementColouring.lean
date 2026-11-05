import MettapediaFourColor.NativeRefinementOldVertices
import Mathlib.Data.ZMod.Basic

/-!
# Affine colour transport through triangular coordinates

The four colours form the two-dimensional vector space over the field
with two elements. Barycentric interpolation gives one compatible colour
on every actual refined vertex. Every fine edge changes the colour by
one nonzero coarse-edge difference. This transports a proved coarse
colouring; it does not infer a colouring of an uncoloured coarse map.
-/
namespace FourColor.AffineRefinementColouring
open Mettapedia.GraphTheory.FourColor EulerianSphere
open TriangularRefinementCoordinates TriangularCellSubdivision TriangularRefinementFaces
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev Palette := Fin 2 → ZMod 2

def localColour {k : ℕ} (col : Fin 3 → Palette) (d : TriangularCellSubdivision.Dart k) : Palette :=
  k * col 0 + (point d).1 * (col 1-col 0) + (point d).2 * (col 2-col 0)

theorem local_turn_ne {k : ℕ} (col : Fin 3 → Palette)
    (proper : ∀ i : Fin 3, col i ≠ col (i+1)) (d : TriangularCellSubdivision.Dart k) :
    localColour col d ≠ localColour col (turn d) := by
  rcases d with ⟨⟨⟨b,i,j⟩,bound⟩,s⟩
  have p01 := proper 0
  have p12 := proper 1
  have p20 := proper 2
  simp only [Fin.reduceAdd] at p01 p12 p20
  cases b <;> fin_cases s <;> simp only [localColour,point,turn,Fin.reduceFinMk,Fin.val_zero,
    Fin.val_one,Fin.isValue,Fin.val_ofNat,Fin.reduceAdd] <;> push_cast
  · intro same; apply p01; linear_combination same
  · intro same; apply p12; linear_combination same
  · intro same; apply p20; linear_combination same
  · intro same; apply p20; linear_combination -same
  · intro same; apply p01; linear_combination -same
  · intro same; apply p12; linear_combination -same

variable {C V : Type} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
  {A : TriangularRefinement.Coarse C} (L : Labels (V := V) A) (col : V → Palette)
  {k : ℕ} [NeZero k]

def colour (v : OrbitFace (TriangularRefinement.map (k := k) A)) : Palette :=
  ∑ x, (faceReading L v x : Palette) * col x

theorem readback (d : TriangularRefinement.Dart C k) :
    colour L col (dartOrbitFace (TriangularRefinement.map (k := k) A) d) =
      localColour (fun i => col (L.vertex (d.1,i))) d.2 := by
  have bound := point_bound d.2
  simp only [colour,face_readback,reading,localReading,Nat.cast_add,Nat.cast_mul,
    add_mul,Finset.sum_add_distrib]
  have weighted (u : V) (n : ℕ) :
      ∑ x, (n : Palette) * (weight u x : Palette) * col x = n * col u := by
    simp [weight,Finset.mul_sum,ite_mul,mul_ite]
  rw [weighted,weighted,weighted]
  rw [Nat.sub_sub, Nat.cast_sub bound]
  simp only [Nat.cast_add,localColour]
  ring

variable (proper : ∀ c i, col (L.vertex (c,i)) ≠ col (L.vertex (c,i+1)))

include proper

theorem edge_ne (d : TriangularRefinement.Dart C k) :
    colour L col (dartOrbitFace (TriangularRefinement.map (k := k) A) d) ≠
      colour L col (dartOrbitFace (TriangularRefinement.map (k := k) A)
        ((TriangularRefinement.map (k := k) A).alpha d)) := by
  rw [dartOrbitFace_alpha_eq_dartOrbitFace_rho,
    readback,readback]
  exact local_turn_ne _ (proper d.1) d.2


/-- The affine values are colours of the actual native dual vertices. -/
def colouring (two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided
    (TriangularRefinement.map (k := k) A)) :
    (rotationPrimalGraph (CubicDualGeometry.dual
      (TriangularRefinement.map (k := k) A) two)).Coloring Palette :=
  .mk (colour L col) (by rintro _ _ ⟨d, rfl, rfl⟩; exact edge_ne L col proper d)

omit [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V] [NeZero k] in
/-- A fixed identification of the vector-space palette with four colours. -/
def paletteEquiv : Palette ≃ Fin 4 :=
  Fintype.equivFinOfCardEq (by simp [Palette, Fintype.card_fun, ZMod.card])

end
end FourColor.AffineRefinementColouring
