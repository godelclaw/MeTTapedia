import Mettapedia.Combinatorics.WitnessRigidity.CubicConeCoordinates
import Mathlib.Algebra.Polynomial.Roots

/-!
# A homogeneous cubic separating the target gives the local plane bound
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubicCone
open Finset CubicTest Module
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

open Polynomial

theorem cubic_roots (a b c d : ℚ) (hd : d ≠ 0) (t : Finset ℚ)
    (zero : ∀ r ∈ t, a + r * (b + r * (c + r * d)) = 0) : t.card ≤ 3 := by
  let f := C c + X * C d
  let g := C b + X * f
  let p := C a + X * g
  have df : f.natDegree = 1 := by
    rw [show f = C c + X * C d from rfl,natDegree_C_add,
      natDegree_mul X_ne_zero (C_ne_zero.mpr hd),natDegree_X,natDegree_C]
  have dg : g.natDegree = 2 := by
    unfold g
    rw [natDegree_C_add,natDegree_mul X_ne_zero (ne_zero_of_natDegree_gt
      (show 0 < f.natDegree by omega)),natDegree_X,df]
  have dp : p.natDegree = 3 := by
    unfold p
    rw [natDegree_C_add,natDegree_mul X_ne_zero (ne_zero_of_natDegree_gt
      (show 0 < g.natDegree by omega)),natDegree_X,dg]
  rw [← dp]
  apply card_le_degree_of_subset_roots
  intro r hr
  apply (mem_roots (ne_zero_of_natDegree_gt (by omega : 0 < p.natDegree))).mpr
  simpa only [IsRoot,p,g,f,eval_add,eval_mul,eval_C,eval_X] using zero r hr

/-- Only the restrictions parallel to the target have to be presented. -/
def cubic (s : V) (h : Dual ℚ V) (one : h s = 1) (F : V → ℚ)
    (away : F s ≠ 0) (hom : ∀ (r : ℚ) v, F (r • v) = r^3 * F v)
    (line : ∀ v, ∃ a b c, ∀ r : ℚ, F (v + r • s) = a + r * (b + r * (c + r * F s))) :
    Cone V where
  target := s
  height := h
  norm := one
  allowed v := F v = 0 ∧ v ≠ 0
  scale v ok r ne := ⟨by rw [hom,ok.1,mul_zero],smul_ne_zero ne ok.2⟩
  off v ok eq := by
    have ne : h v ≠ 0 := fun z => ok.2 (by simpa only [z,zero_smul] using eq)
    have bad : F (h v • s) = 0 := eq ▸ ok.1
    rw [hom] at bad
    exact mul_ne_zero (pow_ne_zero _ ne) away bad
  cap v t ok := by
    obtain ⟨a,b,c,eq⟩ := line v
    exact cubic_roots a b c (F s) away t fun r hr => (eq r).symm.trans (ok r hr).1

end Mettapedia.Combinatorics.WitnessRigidity.CubicCone
