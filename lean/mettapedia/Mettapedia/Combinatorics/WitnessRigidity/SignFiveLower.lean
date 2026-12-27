import Mettapedia.Combinatorics.WitnessRigidity.SignFiveBlocks

/-!
# Thirteen rational matrices cannot realize sign on five triples
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignFive
open Finset SignProduct
open scoped Classical

variable {I : Type*} [Fintype I]

open Submodule

theorem cubic : F ∈ SchurCode.coordinates (Fin 6) * SchurCode.coordinates (Fin 6) *
    SchurCode.coordinates (Fin 6) := by
  have coord (j : Fin 6) : (fun x : Word => x j) ∈ SchurCode.coordinates (Fin 6) :=
    subset_span ⟨j,rfl⟩
  exact sub_mem (mul_mem_mul (mul_mem_mul (coord 0) (coord 1)) (coord 2))
    (mul_mem_mul (mul_mem_mul (coord 3) (coord 4)) (coord 5))

omit [Fintype I] in
theorem separated (A : I → Weights) (j : Fin 5) : SchurCode.Separated sign (localWord A j) :=
  ⟨F,cubic,by decide +kernel,fun _ => vanishes _⟩

/-- No hypothesis on zeros or on entries outside the five diagonal blocks. -/
theorem Identity.minimum {A : I → Weights} (e : Identity A) : 14 ≤ Fintype.card I :=
  (identity_iff.mp e).lower (separated _ _) (separated _ _) (separated _ _)
    (separated _ _) (separated _ _)

end Mettapedia.Combinatorics.WitnessRigidity.SignFive
