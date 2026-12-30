import Mettapedia.Combinatorics.WitnessRigidity.AliasGrowthGraph
import Mettapedia.Combinatorics.WitnessRigidity.PrimeTableMass

/-!
# Every uninspected site can change the answer
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
open Finset CrossRead AddressMix AliasGrowth
open scoped Classical

noncomputable section

variable {I X : Type} [AddCommGroup X] [Fintype I] {C : Code I X} {P : Finset I}
variable {p : ℕ} {x y : Bits I}

variable {Y : Type} [Fintype Y] {U : Finset Y} {a b : Bits Y}
variable {u : Y → Table p X} {ι : X ↪ ZMod p}

omit [Fintype Y] in
theorem insert_site (U : Finset Y) (a c : Bits Y) {j : Y} (hj : j ∉ U) (v : Bool) :
    splice (insert j U) (changeBit a j v) c = splice U a (changeBit c j v) := by
  funext i
  by_cases he : i = j
  · subst i
    simp [splice,hj,changeBit]
  simp [splice,he,change_other]

omit [Fintype Y] [AddCommGroup X] in
theorem insert_sum (u : Y → Table p X) (U : Finset Y) (a : Bits Y) {j : Y}
    (hj : j ∉ U) (v : Bool) :
    sumBits u (insert j U) (changeBit a j v) =
      (if v then u j else 0) + sumBits u U a := by
  rw [sumBits,sum_insert hj]
  refine congrArg₂ (· + ·) (by simp [changeBit]) (sum_congr rfl ?_)
  intro i hi
  rw [change_other (show i ≠ j by rintro rfl;contradiction)]

theorem first_bit (hp : 3 < p) (hu : Function.Surjective (sumBits u Uᶜ))
    {i : I} (hi : i ∉ P) (C : Code I X) (ι : X ↪ ZMod p) (x : Bits I) (a : Bits Y) :
    ¬∀ c, good C ι u (splice P x (changeBit x i false)) (splice U a c) ↔
      good C ι u (splice P x (changeBit x i true)) (splice U a c) := by
  intro h
  have he := congrFun (response hp hu h).1 i
  simp [splice,hi,changeBit] at he

theorem second_bit (hp : 3 < p) {j : Y} (hj : j ∉ U)
    (hu : Function.Surjective (sumBits u (insert j U)ᶜ)) (hn : u j none ≠ 0)
    (C : Code I X) (ι : X ↪ ZMod p) (x : Bits I) (a : Bits Y) :
    ¬∀ c, good C ι u x (splice U a (changeBit c j false)) ↔
      good C ι u x (splice U a (changeBit c j true)) := by
  intro h
  simp only [← insert_site U a _ hj] at h
  have he := (response hp hu h).2
  rw [insert_sum _ _ _ hj,insert_sum _ _ _ hj] at he
  have ht := (Prod.mk.inj he).2
  simp [hn] at ht

end

end Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
