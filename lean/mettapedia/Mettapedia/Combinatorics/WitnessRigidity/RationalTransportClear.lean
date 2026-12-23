import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportMinor

/-!
# One positive denominator clears every coordinate of a uniquely determined vector
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
open Finset
open scoped Classical

open Matrix

variable {R U : Type*} [Fintype R] [Fintype U] [DecidableEq U]

abbrev realMatrix (A : Matrix R U ℤ) := A.map (Int.castRingHom ℝ)

theorem clear (B : Matrix U U ℤ) (x : U → ℝ) (b : U → ℤ)
    (h : realMatrix B *ᵥ x = fun i => (b i : ℝ)) (i : U) :
    ∃ a : ℤ, (B.det.natAbs : ℝ) * x i = a := by
  let c := Int.castRingHom ℝ
  have he : c ((B.adjugate *ᵥ b) i) = c B.det * x i := by
    rw [c.map_mulVec]
    change (c.mapMatrix B.adjugate *ᵥ (fun j => (b j : ℝ))) i = _
    rw [← h,c.map_adjugate,c.map_det]
    change ( (c.mapMatrix B).adjugate *ᵥ c.mapMatrix B *ᵥ x ) i = _
    rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
    rfl
  change (((B.adjugate *ᵥ b) i : ℤ) : ℝ) = (B.det : ℝ) * x i at he
  rw [← Int.cast_natCast,Int.natCast_natAbs]
  rcases le_total 0 B.det with hh|hh
  · rw [abs_of_nonneg hh]
    exact ⟨_,he.symm⟩
  refine ⟨-((B.adjugate *ᵥ b) i),?_⟩
  rw [abs_of_nonpos hh,Int.cast_neg,Int.cast_neg,he,neg_mul]

end Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
