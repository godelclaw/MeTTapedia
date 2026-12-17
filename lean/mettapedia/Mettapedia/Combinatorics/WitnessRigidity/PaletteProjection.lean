import Mettapedia.Combinatorics.WitnessRigidity.PalettePairs

/-!
# Projection with arbitrary witness tests and no mixed terms
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

variable {I J : Type} {Y Z : Type*} [AddCommGroup Y] [Module F Y] {P : Input I → Y}
    {T : Z → Y}

def Recognizes (P : Input I → Y) (T : Z → Y) : Prop :=
  ∀ p : Input I, (∃ z, P p = T z) ↔ Valid p.1 p.2

omit [Module F Y] [AddCommGroup Y] in
theorem Recognizes.separates (a : Recognizes P T) : Separating P := by
  intro p r e v
  apply (a _).mp
  rw [← e]
  exact (a _).mpr v

theorem Recognizes.bound [Fintype I] [Fintype Z] (a : Recognizes P T)
    (h : Quadratic P) : lower (Fintype.card I) ≤ Fintype.card Z := by
  have b : P '' legal I ⊆ Set.range T := by
    rintro _ ⟨p,g,rfl⟩
    obtain ⟨z,e⟩ := (a _).mpr g
    exact ⟨_,e.symm⟩
  have u := floor _ I rfl P h a.separates
  exact u.trans ((Set.ncard_le_ncard b (Set.finite_range T)).trans
    (by simpa using Set.ncard_image_le (s := Set.univ) (f := T)))

/-- Every solution of the projection problem through five pairs at
half rate must mix some input and witness variable. -/
theorem beyond_half [Fintype I] [Fintype J] {T : Vec J → Y}
    (a : Recognizes P T) (h : Quadratic P) (n : 1 ≤ Fintype.card I) (m : Fintype.card I ≤ 5) :
    Fintype.card I < 2 * Fintype.card J := by
  classical
  have k := a.bound h
  simp only [Vec,Fintype.card_fun,F,ZMod.card] at k
  by_contra! e
  have l : lower (Fintype.card I) ≤ 3 ^ (Fintype.card I / 2) :=
    k.trans (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega))
  generalize Fintype.card I = i at n m l
  interval_cases i <;> revert l <;> decide

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
