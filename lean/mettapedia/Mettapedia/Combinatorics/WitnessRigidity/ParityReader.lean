import Mettapedia.Combinatorics.WitnessRigidity.ParityInputs
import Mettapedia.Combinatorics.WitnessRigidity.ParityConcentration

/-!
# Affine prediction with public access to every bit

An arbitrary spanning linear combination of the requested parities
can be used as the target. Each prediction has one coefficient per
raw bit in the entire input.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

variable {V B L : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
  [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]

def appendParity (x : L → Bool) : Masks (Option L) :=
  ⟨fun i => Option.elim i (productBit x) x,by
    rw [Fintype.prod_option]
    change spin F (productBit x) * (∏ j, spin F (x j)) = 1
    rw [← spin_product,spin_sq]⟩

omit [DecidableEq L] in
theorem recover (y : Masks (Option L)) : appendParity (fun j => y.val (some j)) = y := by
  apply Subtype.ext
  funext i
  cases i with
  | some => rfl
  | none =>
    have eq := y.property
    rw [Fintype.prod_option,← spin_product (fun j => y.val (some j))] at eq
    change productBit (fun j => y.val (some j)) = y.val none
    revert eq
    generalize y.val none = b
    generalize productBit (fun j => y.val (some j)) = c
    cases b <;> cases c <;> decide

def extended (B L : Type*) [Fintype L] : (B → L → Bool) ≃ (B → Masks (Option L)) where
  toFun x b := appendParity (x b)
  invFun y b j := (y b).val (some j)
  left_inv _ := rfl
  right_inv y := funext fun b => recover (y b)

def target (d : B → V) (x : B → L → Bool) : V :=
  ∑ b, signedParity (x b) • d b

def columns (d : B → V) (A : B → L → V) (b : B) : Option L → V
  | none => d b
  | some j => - A b j

omit [Module.Finite F V] [DecidableEq B] [DecidableEq L] in
theorem residual (d : B → V) (A : B → L → V) (z : V) (x : B → L → Bool) :
    target d x = reader A z x ↔ randomSum (columns d A) (extended B L x) = z := by
  unfold reader
  rw [← sub_eq_iff_eq_add, target,← sum_sub_distrib]
  have eq (b : B) : signedParity (x b) • d b - ∑ j, spin F (x b j) • A b j =
      ∑ i, spin F (((extended B L) x b).val i) • columns d A b i := by
    rw [Fintype.sum_option]
    change _ = spin F (productBit (x b)) • d b + ∑ j, spin F (x b j) • -A b j
    rw [spin_product]
    simp only [signedParity,smul_neg,sum_neg_distrib,sub_eq_add_neg]
  simp_rw [eq]
  rfl

def Seeds (d : B → V) (A : B → L → V) (D : Submodule F V) :=
  ∀ W : Submodule F V, D ≤ W → (∀ b j, A b j ∈ W → d b ∈ W) → W = ⊤

omit [DecidableEq B] [DecidableEq L] [Fintype L] [Fintype B] [Module.Finite F V] in
theorem seeds_iff {d : B → V} {A : B → L → V} {D : Submodule F V} :
    Seeds d A D ↔ Generates (columns d A) none D := by
  constructor
  · intro h W le closed
    exact h W le fun b j m => closed b (some j) (by simp) (W.neg_mem m)
  intro h W le closed
  apply h W le
  rintro b (_|j) ne m
  · contradiction
  exact closed b j (by simpa [columns] using m)

theorem affine_agreement {d : B → V} (many : 11 ≤ Fintype.card L)
    (gen : Submodule.span F (Set.range d) = ⊤) (A : B → L → V) (z : V)
    {k : ℕ} (hard : ∀ D, Seeds d A D → k ≤ finrank F D) :
    (𝔼 x, hit (target d x = reader A z x)) ≤
      (1/2 : ℝ)^finrank F V * factor (Fintype.card L-1) ^ k := by
  refine le_trans (le_of_eq ?_) (concentration (a := columns d A)
    (by rw [Fintype.card_option]; omega) (by omega) none gen
    (fun D g => hard D (seeds_iff.mpr g)) z)
  exact Fintype.expect_equiv (extended B L) _ _ fun x => congrArg hit (propext (residual d A z x))

omit [DecidableEq B] [DecidableEq L] in
theorem all_parities (x : B → L → Bool) :
    target (Pi.basisFun F B) x = fun b => signedParity (x b) :=
  (Pi.basisFun F B).sum_repr (fun b => signedParity (x b))

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
