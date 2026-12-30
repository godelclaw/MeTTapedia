import MettapediaFourColor.EdgeTurnProduct
import MettapediaFourColor.LocalPortPersistSupply

/-!
# A punctured five-star and the obstruction at six
-/
namespace FourColor.EdgeTurn
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24StellarDualStructure EulerianSphere
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open Augment.Local

/-- Two neighbours have the same colour across this spoke. -/
def compareAcross (a b : Ink) : F2 := if a = b then 1 else 0

def boundary5 (a b c d e : Ink) :=
  [compareAcross e b,compareAcross a c,compareAcross b d,compareAcross c e,compareAcross d a]

/-- Around a proper five-cycle there is a repeated colour.
Exactly one such pair means a reflection. Two pairs leave a
triangle frame with no displacement or change of sign. -/
theorem pentagon : ∀ a b c d e : Ink, a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ a →
    (run (boundary5 a b c d e) = 0 ↔
      ∃ x : Ink, a ≠ x ∧ b ≠ x ∧ c ≠ x ∧ d ≠ x ∧ e ≠ x) := by
  decide +kernel

def boundary6 (a b c d e f : Ink) :=
  [compareAcross f b,compareAcross a c,compareAcross b d,
   compareAcross c e,compareAcross d f,compareAcross e a]

def opens6 (a b c d e f : Ink) :=
  ∃ x : Ink, a ≠ x ∧ b ≠ x ∧ c ≠ x ∧ d ≠ x ∧ e ≠ x ∧ f ≠ x

/-- This inference does not extend to an arbitrary exterior at six.
Its four colours can exhibit the very same comparisons. -/
theorem six_can_lie (a b c d : Ink) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    boundary6 a b c a b c = boundary6 a b c d b c ∧
    run (boundary6 a b c d b c) = 0 ∧
    opens6 a b c a b c ∧ ¬opens6 a b c d b c := by
  have z : run [0,0,0,0,0,0] = 0 := by decide
  simp only [boundary6,compareAcross,ac,bd,ab.symm,bc.symm,cd.symm,ite_false]
  refine ⟨trivial,z,⟨d,ad,bd,cd,ad,bd,cd⟩,?_⟩
  rintro ⟨x,ax,bx,cx,dx,_⟩
  have h : ∀ a b c d x : Ink, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      a ≠ x → b ≠ x → c ≠ x → d = x := by decide +kernel
  exact dx (h a b c d x ab ac ad bc bd cd ax bx cx)


end
end FourColor.EdgeTurn
