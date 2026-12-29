import MettapediaFourColor.LocalPortBinaryRows

/-!
# A return must change a physical exterior edge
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

variable {z : Fin 6 → W} {B C D A X' Y' : W → F2}

theorem split_short (s : Triangles H) (d : PlanarCuts H z)
    (xy : Fits H X Y) (ya : Fits H Y A) (y : Y ∘ z = hinge) (a : A ∘ z = alt)
    {i : Fin 6} (m : X (z i) ≠ X (z (i + 1)))
    (n : hinge i ≠ hinge (i + 1)) (l : alt i ≠ alt (i + 1)) : ¬Fits H A X := by
  intro ax
  rw [← y] at n
  rw [← a] at l
  exact (triple s xy ya ax (d.rim i)).elim m (fun u => u.elim n l)

theorem split_long (int : Contour.Integrates H) (d : PlanarCuts H z)
    (xy : Fits H X Y) (yb : Fits H Y B) (bc : Fits H B C) (cd : Fits H C D)
    (da : Fits H D A) (x : X ∘ z = west) (y : Y ∘ z = hinge)
    (b : B ∘ z = mid) (c : C ∘ z = low) (v : D ∘ z = high) (a : A ∘ z = alt) :
    ¬ Fits H A X := by
  intro ax
  have t := parity int d.rim xy yb bc cd da ax 0
  rw [show compareSix X Y B C D A ∘ z = compareSix
      (X ∘ z) (Y ∘ z) (B ∘ z) (C ∘ z) (D ∘ z) (A ∘ z) from rfl, x,y,b,c,v,a] at t
  exact absurd t (by decide +kernel)

def Different (H : SimpleGraph W) (p q : W → Ink) :=
  ∃ i j, H.Adj i j ∧ Cube.name p i j ≠ Cube.name q i j

theorem different {read : Ink → F2}
    (l : ∀ i j, read (Cube.name p i j) = X i + X j)
    (r : ∀ i j, read (Cube.name q i j) = X' i + X' j)
    (n : ¬Fits H A X) (f : Fits H A X') : Different H p q := by
  by_contra g
  apply n
  intro i j e a w
  have h : Cube.name p i j = Cube.name q i j := by
    exact Classical.byContradiction fun c => g ⟨i,j,e,c⟩
  have k := congrArg read h
  rw [l,r] at k
  exact f e a ((show ∀ x y v w : F2, x+y = v+w → x = y → v = w by decide +kernel)
    _ _ _ _ k w)

theorem different_first (n : ¬Fits H A X) (f : Fits H A X') :
    Different H (pair X Y) (pair X' Y') :=
  different (read := Prod.fst) (fun _ _ => rfl) (fun _ _ => rfl) n f

theorem different_sum (n : ¬Fits H A (X+Y)) (f : Fits H A (X' + Y')) :
    Different H (pair X Y) (pair X' Y') := by
  have read (U V : W → F2) (i j : W) :
      (Cube.name (pair U V) i j).1 + (Cube.name (pair U V) i j).2 =
        (U+V) i + (U+V) j := by
    exact add_add_add_comm (U i) (U j) (V i) (V j)
  exact different (read := fun t => t.1 + t.2) (read X Y) (read X' Y') n f

end
end FourColor.Augment.Local.Port.Vertex.Binary
