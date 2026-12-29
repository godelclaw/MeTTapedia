import MettapediaFourColor.LocalPortBinarySix

/-!
# Opposite changes on a six-cycle give a boundary parity test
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

variable {A B C D E F : W → F2}

def compare (X Y Z : W → F2) (i : W) : Ink := (X i + Y i,Y i + Z i)

theorem comparison (i j k : W)
    (e : dir i j k X = dir i j k Y ∨ dir i j k Y = dir i j k Z ∨
         dir i j k X = dir i j k Z) :
    compare X Y Z i = compare X Y Z j ∨ compare X Y Z j = compare X Y Z k ∨
    compare X Y Z k = compare X Y Z i :=
  (show ∀ x y z u v w a b c : F2,
      ((x+y,y+z) = (u+v,v+w) ∨ (u+v,v+w) = (a+b,b+c) ∨ (x+y,y+z) = (a+b,b+c)) →
      (x+u,u+a) = (y+v,v+b) ∨ (y+v,v+b) = (z+w,w+c) ∨
      (z+w,w+c) = (x+u,u+a) by decide +kernel)
    (X i) (X j) (X k) (Y i) (Y j) (Y k) (Z i) (Z j) (Z k) e

def compareSix (A B C D E F : W → F2) := compare (A+D) (B+E) (C+F)

theorem opposite (ab : Fits H A B) (bc : Fits H B C) (cd : Fits H C D)
    (de : Fits H D E) (ef : Fits H E F) (fa : Fits H F A)
    {i j k : W} (ij : H.Adj i j) (jk : H.Adj j k) (ki : H.Adj k i) :
    let g := compareSix A B C D E F
    g i = g j ∨ g j = g k ∨ g k = g i := by
  dsimp only [compareSix]
  apply comparison
  simp only [dir_add]
  have l := distinct ab ij jk ki
  have m := distinct cd ij jk ki
  have r := distinct ef ij jk ki
  exact six_labels _ _ _ _ _ _ l.2.2 (distinct bc ij jk ki).2.2
    m.2.2 (distinct de ij jk ki).2.2 r.2.2 (distinct fa ij jk ki).2.2
    l.1 l.2.1 m.1 m.2.1 r.1 r.2.1

theorem parity {k : ℕ} [NeZero k] {z : Fin k → W}
    (int : Contour.Integrates H) (ring : ∀ i, H.Adj (z i) (z (i + 1)))
    (ab : Fits H A B) (bc : Fits H B C) (cd : Fits H C D)
    (de : Fits H D E) (ef : Fits H E F) (fa : Fits H F A) (d : F2) :
    let g := compareSix A B C D E F ∘ z
    ∑ i, Trail.stamp d (g i) (g (i + 1)) = 0 :=
  Trail.census int ring _ (fun _ _ _ => opposite ab bc cd de ef fa) d

end
end FourColor.Augment.Local.Port.Vertex.Binary
