import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportPrecision

/-!
# A sparse system for normalized signed masses with prescribed component balances
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
open Finset
open scoped Classical

variable {I Z : Type*} [Fintype I] [Fintype Z]

def incidence (L : Z → Prop) (f : I → Z → Z) : Matrix (Option (I × Z)) Z ℤ :=
  Matrix.of fun r z => match r with
    | none => if L z then 1 else 0
    | some (i,t) => if f i z = t then 1 else 0

theorem sparse (L : Z → Prop) (f : I → Z → Z) (z : Z) :
    ∑ r, |incidence L f r z| ≤ (↑(Fintype.card I + 1) : ℤ) := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  by_cases h : L z <;> simp [incidence,h,apply_ite,add_comm]

omit [Fintype I] [Fintype Z] in
theorem binary (L : Z → Prop) (f : I → Z → Z) (r) (z) :
    |incidence L f r z| ≤ 1 := by
  rcases r with _|⟨i,t⟩ <;> simp [incidence,apply_ite] <;> split <;> norm_num

def onLeft (L : Z → Prop) (v : Z → ℝ) :=
  ∑ z, if L z then v z else 0

open Matrix

omit [Fintype I] in
theorem normal (L : Z → Prop) (f : I → Z → Z) (v : Z → ℝ) :
    (realMatrix (incidence L f) *ᵥ v) none = onLeft L v := by
  simp [mulVec,dotProduct,realMatrix,incidence,onLeft,ite_mul]

end Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
