import Mettapedia.Combinatorics.WitnessRigidity.TableRestrictionWidth

/-!
# Free widths and complete price spectra pass through table equivalence
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TableRestriction
open Finset Priced TaggedWitness Profile
open scoped Classical

variable {W X U Y P : Type*} {R : W → X → Prop} {S : U → Y → Prop}
variable {V Z : Type*} {T : V → Z → Prop}

variable [Fintype W] [Fintype U]

theorem Below.ordered (h : Below R S) (L : Type*) [LinearOrder L] [Nonempty L] :
    best L R univ ≤ best L S univ := by
  simpa only [mul_one] using h.bound (total (le_total (α := L)))

theorem Same.ordered (h : Same R S) (L : Type*) [LinearOrder L] [Nonempty L] :
    best L R univ = best L S univ :=
  le_antisymm (h.1.ordered L) (h.2.ordered L)

theorem one (R : W → X → Prop) : best (Fin 1) R univ = freeWidth R univ := by
  have eq (n : ℕ) : n ≤ best (Fin 1) R univ ↔ n ≤ freeWidth R univ := by
    rw [levels,one_block_iff,free_iff]
  exact le_antisymm ((eq _).mp le_rfl) ((eq _).mpr le_rfl)

theorem Below.free (h : Below R S) : freeWidth R univ ≤ freeWidth S univ := by
  rw [← one,← one]
  exact h.ordered _

theorem Same.free (h : Same R S) : freeWidth R univ = freeWidth S univ :=
  le_antisymm h.1.free h.2.free

end Mettapedia.Combinatorics.WitnessRigidity.TableRestriction
