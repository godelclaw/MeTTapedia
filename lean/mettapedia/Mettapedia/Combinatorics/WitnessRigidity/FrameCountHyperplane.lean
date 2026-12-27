import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Counting the rows on which a linear form does not vanish
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FrameCount
open Finset Submodule Module
open scoped Classical

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [Fintype V] {k n : ℕ}

noncomputable section

def hits (g : V →ₗ[K] K) : Finset V := univ.filter (fun v => g v ≠ 0)

omit [Fintype K] in
theorem mem_hits (g : V →ₗ[K] K) (v : V) : v ∈ hits g ↔ g v ≠ 0 := by
  simp [hits]

omit [Fintype K] in
theorem codim {g : V →ₗ[K] K} (h : g ≠ 0) :
    finrank K (LinearMap.ker g) + 1 = finrank K V := by
  have a := g.finrank_range_add_finrank_ker
  have b := (LinearMap.range g).finrank_le
  rw [finrank_self] at b
  have c : finrank K (LinearMap.range g) ≠ 0 :=
    fun e => h (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp e))
  omega

theorem hits_exact {g : V →ₗ[K] K} (h : g ≠ 0) :
    (Fintype.card K : ℚ) * (hits g).card =
      (Fintype.card K - 1 : ℚ) * Fintype.card V := by
  have e := card_filter_add_card_filter_not (s := univ) (fun x => g x = 0)
  rw [card_univ, ← Fintype.card_subtype] at e
  change Fintype.card (LinearMap.ker g) + (hits g).card = Fintype.card V at e
  have a : Fintype.card V = Fintype.card (LinearMap.ker g) * Fintype.card K := by
    rw [Module.card_eq_pow_finrank (K := K) (V := V),
      Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker g),← codim h,pow_succ]
  have u : (Fintype.card (LinearMap.ker g) : ℚ) + (hits g).card = Fintype.card V := by
    exact_mod_cast e
  have w : (Fintype.card V : ℚ) = Fintype.card (LinearMap.ker g) * (Fintype.card K : ℚ) := by
    exact_mod_cast a
  linear_combination (Fintype.card K : ℚ) * u + w

omit [Fintype K] in
theorem hits_subspace (g : V →ₗ[K] K) (W : Submodule K V) :
    ((hits g).filter (· ∈ W)).card = (hits (g.comp W.subtype)).card := by
  symm
  apply card_bij (fun (i : W) _ => (i : V))
  · intro i h
    exact mem_filter.mpr ⟨(mem_hits ..).mpr ((mem_hits (g.comp W.subtype) i).mp h),i.property⟩
  · intro i _ j _ e
    exact Subtype.ext e
  intro i h
  obtain ⟨a,b⟩ := mem_filter.mp h
  exact ⟨⟨i,b⟩,(mem_hits ..).mpr ((mem_hits g i).mp a),rfl⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.FrameCount
