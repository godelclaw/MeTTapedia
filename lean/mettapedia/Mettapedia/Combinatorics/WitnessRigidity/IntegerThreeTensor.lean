import Mettapedia.Combinatorics.WitnessRigidity.IntegerThreeExact

/-!
# The integer formula on all maps, including those with repeated values
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegerThree
open Finset Matrix
open scoped Classical

variable {T : Type*} [Fintype T] {d : ℤ} {X Y Z : Rows T}

def Decomposition (d : ℤ) (n : ℕ) :=
  ∃ (c : Fin n → ℤ) (A : Fin n → F → F → ℤ), ∀ u : F → F,
    ∑ r, c r * ∏ i, A r i (u i) = if Function.Bijective u then d else 0

theorem maps (u : F → F) : Function.Bijective u ↔
    u 0 ≠ u 1 ∧ u 0 ≠ u 2 ∧ u 1 ≠ u 2 := by
  rw [← Finite.injective_iff_bijective]
  exact (show ∀ v : F → F, Function.Injective v ↔
      v 0 ≠ v 1 ∧ v 0 ≠ v 2 ∧ v 1 ≠ v 2 by
    unfold Function.Injective
    decide +kernel) u

private theorem last {α : Type*} (i j k : α) : ![i,j,k] (2 : F) = k := rfl

theorem terms_iff (d : ℤ) (n : ℕ) : Decomposition d n ↔ Terms d n := by
  constructor
  · rintro ⟨c,A,h⟩
    refine ⟨fun i r => c r * A r 0 i,fun j r => A r 1 j,fun k r => A r 2 k,?_⟩
    intro i j k
    have e := h ![i,j,k]
    simp only [maps,Fin.prod_univ_three,cons_val_zero,cons_val_one,last,mul_assoc] at e
    simpa only [entry,mul_assoc] using e
  rintro ⟨X,Y,Z,h⟩
  refine ⟨fun _ => 1,fun r => ![fun i => X i r,fun i => Y i r,fun i => Z i r],?_⟩
  intro u
  simpa only [maps,Fin.prod_univ_three,cons_val_zero,cons_val_one,last,
    one_mul,entry,mul_assoc] using h (u 0) (u 1) (u 2)

theorem rank_exact (d : ℤ) (nz : d ≠ 0) :
    IsLeast {n | Decomposition d n} (if (4:ℤ) ∣ d then 4 else 5) := by
  simp_rw [terms_iff]
  exact exact_count nz

theorem residue_two (d : ℤ) (even : d % 4 = 2) :
    IsLeast {n | Decomposition d n} 5 := by
  have a : ¬ (4:ℤ) ∣ d := by omega
  simpa only [ite_eq_right a] using rank_exact d (by omega)

end Mettapedia.Combinatorics.WitnessRigidity.IntegerThree
