import Mettapedia.Combinatorics.WitnessRigidity.CutGapReadings

/-!
# Rank-one factorizations on every bipartition
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CutGap
open Finset Matrix PrefixRank
open scoped Classical

variable {K R A U V W : Type*} [Field K] [CommRing R] [Algebra K R]
variable [AddCommGroup A] [Module K A] {w : ℕ}

open Polynomial
noncomputable section
variable {D : Type*} [CommRing D] [Algebra K D]
variable {E : Type*} {n h : ℕ}

def mark (K : Type*) [Field K] [Algebra K D] (a : D) : base K D :=
  ⟨X * C a,0,by simp⟩

def output (K : Type*) [Field K] [Algebra K D] (a : D) : base K D :=
  ⟨X ^ 2 * C a,0,by simp [pow_two]⟩

theorem marks (a b : D) : mark K a * mark K b = output K (a*b) := by
  apply Subtype.ext
  change X * C a * (X * C b) = X ^ 2 * C (a*b)
  rw [map_mul]
  ring

theorem observe (a : D) : second (output K a) = a := by
  change (X ^ 2 * C a).coeff 2 = a
  rw [coeff_X_pow_mul _ 2 0,coeff_C_zero]

def letters (v : Fin n → E → D) (x : Word E n) : D := ∏ i, v i (x i)

def mix (s : Set (Fin n)) (x y : Word E n) : Word E n :=
  fun i => if i ∈ s then x i else y i

theorem all_cuts (v : Fin n → E → D) (s : Set (Fin n)) :
    BezoutWidth.Through (Matrix.of fun x y =>
      output K (letters v (mix s x y))) 1 := by
  let l (x : Word E n) := ∏ i, if i ∈ s then v i (x i) else 1
  let r (y : Word E n) := ∏ i, if i ∈ s then 1 else v i (y i)
  have e (x y : Word E n) : letters v (mix s x y) = l x * r y := by
    unfold l r letters
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases h : i ∈ s <;> simp [mix,h]
  simp_rw [e, ← marks]
  exact BezoutWidth.Through.one _ _

theorem tests (v : Fin n → E → D) :
    BezoutWidth.Tests (output K ∘ letters v) 1 := by
  intro j _
  have e (x y : Word E n) : splice j x y = mix {i | i.val < j} x y := by
    funext i
    by_cases h : i.val < j <;> simp [splice,mix,h]
  unfold cut
  simp_rw [Function.comp_apply,e]
  exact all_cuts (K := K) v {i | i.val < j}

end

end Mettapedia.Combinatorics.WitnessRigidity.CutGap
