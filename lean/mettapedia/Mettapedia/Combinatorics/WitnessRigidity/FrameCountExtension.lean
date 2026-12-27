import Mettapedia.Combinatorics.WitnessRigidity.FrameCountHyperplane

/-!
# Extending a tested independent tuple by one more vector
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FrameCount
open Finset Submodule Module
open scoped Classical

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [Fintype V] {k n : ℕ}

noncomputable section

def extend (g : V →ₗ[K] K) (x : Fin k → V) : Finset V :=
  (hits g).filter (· ∉ span K (Set.range x))

omit [Fintype K] [Fintype V] in
theorem kills_span (g : V →ₗ[K] K) (x : Fin k → V) :
    g.comp (span K (Set.range x)).subtype = 0 ↔ ∀ i, g (x i) = 0 := by
  constructor
  · intro h i
    exact DFunLike.congr_fun h ⟨x i,subset_span (Set.mem_range_self i)⟩
  intro h
  have a : span K (Set.range x) ≤ LinearMap.ker g := by
    refine span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact h i
  ext y
  exact a y.property

theorem extensions {g : V →ₗ[K] K} (h : g ≠ 0) {x : Fin k → V} (a : LinearIndependent K x) :
    (Fintype.card K : ℚ) * (extend g x).card =
      (Fintype.card K - 1 : ℚ) * ((Fintype.card V : ℚ) - Fintype.card K ^ k) +
      (if ∀ i, g (x i) = 0 then (Fintype.card K - 1 : ℚ) * Fintype.card K ^ k else 0) := by
  let W := span K (Set.range x)
  have f : Fintype.card W = Fintype.card K ^ k := by
    rw [Module.card_eq_pow_finrank (K := K) (V := W),finrank_span_eq_card a,Fintype.card_fin]
  have e := card_filter_add_card_filter_not (s := hits g) (fun v => v ∈ W)
  rw [hits_subspace g W] at e
  have u : ((hits (g.comp W.subtype)).card : ℚ) + (extend g x).card = (hits g).card := by
    exact_mod_cast e
  have v := hits_exact h
  split
  next b =>
    have z : g.comp W.subtype = 0 := (kills_span g x).mpr b
    rw [z,show hits (0 : W →ₗ[K] K) = ∅ by simp [hits],card_empty,Nat.cast_zero,zero_add] at u
    rw [u,v]
    ring
  next b =>
    have z : g.comp W.subtype ≠ 0 := mt (kills_span g x).mp b
    have d := hits_exact z
    rw [f,Nat.cast_pow] at d
    linear_combination (Fintype.card K : ℚ) * u + v - d

end

end Mettapedia.Combinatorics.WitnessRigidity.FrameCount
