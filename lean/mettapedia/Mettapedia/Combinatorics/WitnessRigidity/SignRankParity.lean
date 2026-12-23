import Mettapedia.Combinatorics.WitnessRigidity.MixedPairs

/-!
# A parity obstruction for three directions
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SignRank
open Finset Module Cross Cross.Ternary Turn Chord Mettapedia.Combinatorics.WitnessRigidity.NormalSpace Twins Detach

/-- The nonzero radial labels at the two opposite shifts, counted modulo two.
The first two vertical columns agree before shifting. The third is invisible
to the vertical reading. -/
def parityTest (c d x y z u v w : F) : Bool :=
  let check := fun t =>
    readPair t (x*(y+z)) 1 z u + readPair t (y*(x+d*z)) 1 (c*z) v +
      readPair t (z*(x+d*y)) 0 (x+c*y) w == 0
  check 1 && check 2

theorem equal_slopes : ∀ c d p q r s : F,
    parityTest c d 1 1 0 (p+q) (r+s) 0 →
    parityTest c d 1 2 0 (p+2*q) (r+2*s) 0 → p = r ∧ q = s := by
  decide +kernel

theorem silent : ∀ c d x y u v w : F,
    parityTest c d x y 0 u v w = parityTest c d x y 0 u v 0 := by
  decide +kernel

/-- Try the origin, the axes and then the four remaining points. -/
def passes (c d p q u v r s w x y : F) :=
  parityTest c d x y 1 (x*p+y*q+u) (x*p+y*q+v) (x*r+y*s+w)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3200000 in
theorem impossible : ∀ c d u v : F, parityTest c d 0 0 1 u v 0 →
    ∀ p r w : F,
    passes c d p 0 u v r 0 w 1 0 → passes c d p 0 u v r 0 w 2 0 →
    ∀ q s : F,
    passes c d p q u v r s w 0 1 → passes c d p q u v r s w 0 2 →
    passes c d p q u v r s w 1 1 → passes c d p q u v r s w 1 2 →
    passes c d p q u v r s w 2 1 → passes c d p q u v r s w 2 2 → False := by
  decide +kernel

theorem obstruction (c d p q u a b v r s w : F)
    (test : ∀ x y z, parityTest c d x y z (x*p+y*q+z*u) (x*a+y*b+z*v) (x*r+y*s+z*w)) :
    False := by
  have t (x y : F) : parityTest c d x y 0 (x*p+y*q) (x*a+y*b) 0 := by
    have h := test x y 0
    rw [silent] at h
    simpa using h
  obtain ⟨rfl,rfl⟩ := equal_slopes c d p q a b (by simpa using t 1 1) (by simpa using t 1 2)
  have f (x y) : passes c d p q u v r s w x y := by simpa [passes] using test x y 1
  refine impossible c d u v ?_ p r w ?_ ?_ q s (f 0 1) (f 0 2)
    (f 1 1) (f 1 2) (f 2 1) (f 2 2)
  · simpa [parityTest,readPair,color] using test 0 0 1
  · simpa [passes] using f 1 0
  · simpa [passes] using f 2 0

end Mettapedia.Combinatorics.WitnessRigidity.SignRank
