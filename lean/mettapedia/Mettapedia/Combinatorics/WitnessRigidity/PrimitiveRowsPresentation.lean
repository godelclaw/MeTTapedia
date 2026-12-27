import Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRowsContent
import Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRowsDimension

/-!
# A presentation of the primitive minors with the full relation space

The content need not be normalized. It is the same scalar for every
minor, including zero ones.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRows
open Finset Matrix MvPolynomial
open scoped Classical

variable {r : ℕ} {σ K R S : Type*}

variable [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  {A B : ArrayM r R} {p : Row r R} {g : R}

theorem Full.proportional (big : Full A) (kept : Kills B (cof A))
    (prim : Primitive p) (e : ∀ i, cof A i = g * p i) :
    ∃ d : R, ∀ j, cof B j = d * p j := by
  obtain ⟨j,hj⟩ := big
  rw [e] at hj
  apply prim.multiple ⟨j,right_ne_zero_of_mul hj⟩
  intro i l
  have eq := kept.cross i l
  rw [e,e,mul_left_comm,mul_left_comm (cof B l)] at eq
  exact mul_left_cancel₀ (left_ne_zero_of_mul hj) eq

omit [IsDomain R] in
theorem primitive_content (prim : Primitive p) (e : ∀ i, cof A i = g * p i) :
    Content (cof A) g := by
  refine ⟨fun i => ⟨_, e i⟩,fun d div => prim.cancel ?_⟩
  exact fun i => (e i) ▸ div i

variable [Field K]

theorem presentation {M : ArrayM r (Poly σ K)} (big : Full M) (dirs : Directions M) :
    ∃ (s : Finset (Fin r)), ∃ T g, Reduction M s T ∧ Saturated M s T ∧
      dimension M = s.card ∧ Primitive (cof T) ∧ Content (cof M) g ∧
      ∀ j, cof M j = g * cof T j := by
  obtain ⟨s,T,h,sat,prim⟩ := primitive_reduction big dirs
  obtain ⟨d,eq⟩ := prim.multiple (q := cof M) h.full fun i j => by
    rw [mul_comm,mul_comm (cof M j)]
    exact h.kills.cross j i
  exact ⟨s,T,d,h,sat,sat.size big h,prim,primitive_content prim eq,eq⟩

end Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRows
