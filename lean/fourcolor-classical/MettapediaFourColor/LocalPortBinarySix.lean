import MettapediaFourColor.LocalPortBinaryDistance
import MettapediaFourColor.LocalPortTrailReflection

/-!
# A six-step law for any triangulated disk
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

/-- The nonzero direction of a binary field on a face records
which one of the three sides has equal values. -/
def dir (i j k : W) (X : W → F2) : Ink := (X i + X j, X j + X k)

theorem dir_add (i j k : W) (X Y : W → F2) :
    dir i j k (X + Y) = dir i j k X + dir i j k Y := by
  ext <;> simp only [dir,Pi.add_apply,Prod.fst_add,Prod.snd_add] <;> abel

variable {i j k : W}

theorem distinct (xy : Fits H X Y) (ij : H.Adj i j) (jk : H.Adj j k) (ki : H.Adj k i) :
    dir i j k X ≠ 0 ∧ dir i j k Y ≠ 0 ∧ dir i j k X ≠ dir i j k Y :=
  (show ∀ x y z u v w : F2, (x = y → u ≠ v) → (y = z → v ≠ w) → (z = x → w ≠ u) →
    (x+y,y+z) ≠ (0 : Ink) ∧ (u+v,v+w) ≠ (0 : Ink) ∧ (x+y,y+z) ≠ (u+v,v+w)
    by decide +kernel) _ _ _ _ _ _ (xy ij) (xy jk) (xy ki)

theorem triple (tri : Triangles H) (xy : Fits H X Y) (yz : Fits H Y Z) (zx : Fits H Z X)
    (ij : H.Adj i j) : X i = X j ∨ Y i = Y j ∨ Z i = Z j := by
  obtain ⟨k,jk,ki⟩ := tri ij
  have t := distinct xy ij jk ki
  have u := distinct yz ij jk ki
  have v := distinct zx ij jk ki
  have key : ∀ a b c : Ink, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → b ≠ c → c ≠ a →
      a.1 = 0 ∨ b.1 = 0 ∨ c.1 = 0 := by decide +kernel
  have f : ∀ x y : F2, x+y = 0 ↔ x = y := by decide +kernel
  simpa only [dir,f] using key _ _ _ t.1 u.1 v.1 t.2.2 u.2.2 v.2.2

/-- Among the three sums of opposite labels, two agree. -/
theorem six_labels (a b c d e f : Ink) (ab : a ≠ b) (bc : b ≠ c) (cd : c ≠ d)
    (de : d ≠ e) (ef : e ≠ f) (fa : f ≠ a)
    (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0) (nd : d ≠ 0) (ne : e ≠ 0) (nf : f ≠ 0) :
    a + d = b + e ∨ b + e = c + f ∨ a + d = c + f :=
  (show ∀ a b c d e f : Ink, a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ f → f ≠ a →
    a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → e ≠ 0 → f ≠ 0 →
    a+d = b+e ∨ b+e = c+f ∨ a+d = c+f by decide +kernel)
    _ _ _ _ _ _ ab bc cd de ef fa na nb nc nd ne nf

end
end FourColor.Augment.Local.Port.Vertex.Binary
