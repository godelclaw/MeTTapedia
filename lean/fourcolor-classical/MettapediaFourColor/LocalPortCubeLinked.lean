import MettapediaFourColor.LocalPortCubeCheck

/-!
# Two opposite colour links force a rotation on a triangle
-/
namespace FourColor.Augment.Local.Port.Vertex.Cube
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}

open Vertex.Exchange.Star.Double

def Linked (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W) :=
  (chains H p (ink 1)).Reachable (z 2) (z 5) ∧
  (chains H p (ink 2)).Reachable (z 1) (z 4)

private theorem normalized (disk : Contour.Integrates H) (ring : Rim H z)
    (ok : Vertex.Proper H p) (word : p ∘ z = doubleWord) (both : Linked H p z)
    (finish : Vertex.Proper H q) (fill : Chamber.Fill (q ∘ z)) (e : q (z 0) = 0) :
    Turns H p q := by
  by_contra small
  have one : ink 1 ≠ 0 := by decide +kernel
  have two : ink 2 ≠ 0 := by decide +kernel
  have tri : ink 3 ≠ 0 := by decide +kernel
  have no := screen (u := q ∘ z) e
  unfold Screen at no
  dsimp only at no
  rw [← word] at no
  have par := parity disk ring (diff p q) (fun _ _ _ a b c => repeated small a b c)
  exact no (finish (ring 0)) (finish (ring 1)) (finish (ring 2))
    (finish (ring 3)) (finish (ring 4)) (finish (ring 5))
    (axis disk ring small finish (i := 2) one both.1)
    (axis disk ring small finish (i := 1) two both.2)
    (circuit disk ring small one) (circuit disk ring small two) (circuit disk ring small tri)
    (third (p := p) (q := q) disk ring small ok finish word) (par 0 (ink 1)) (par 0 (ink 2)) fill

/-- Both original links obstruct every filling which fixes at least
one edge name on each triangle, regardless of how the filling is found. -/
theorem turns (disk : Contour.Integrates H) (ring : Rim H z)
    (ok : Vertex.Proper H p) (word : p ∘ z = doubleWord) (both : Linked H p z)
    (finish : Vertex.Proper H q) (fill : Chamber.Fill (q ∘ z)) : Turns H p q := by
  let c := q (z 0)
  let r := fun i => q i + c
  have same {i j} : name r i j = name q i j :=
    (show ∀ x y c : Ink, x+c+(y+c) = x+y by decide +kernel) _ _ _
  have nz {x y : Ink} (h : x ≠ y) : x+c ≠ y+c := fun e => h (add_right_cancel e)
  have f : Chamber.Fill (r ∘ z) := by
    obtain ⟨x,y,k,a,b,d,e,l,m,n,o⟩ := fill
    exact ⟨x+c,y+c,nz k,nz a,nz b,nz d,nz e,nz l,nz m,nz n,nz o⟩
  have zero : r (z 0) = 0 := (show ∀ x : Ink, x+x = 0 by decide +kernel) _
  obtain ⟨i,j,k,x,y,t,a,b,d⟩ :=
    normalized disk ring ok word both (fun _ _ adj => nz (finish adj)) f zero
  rw [same] at a b d
  exact ⟨i,j,k,x,y,t,a,b,d⟩

end
end FourColor.Augment.Local.Port.Vertex.Cube
