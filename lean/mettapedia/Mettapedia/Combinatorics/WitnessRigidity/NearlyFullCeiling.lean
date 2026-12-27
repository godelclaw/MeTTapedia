import Mettapedia.Combinatorics.WitnessRigidity.NearlyFullExtension

/-!
# The cost of retaining every distinction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.NearlyFull
open Finset DynamicCover Profile Sum ColourBias TreeBias BranchCount Filter
open scoped Classical

variable {V : Type} [Fintype V] {E : V → V → Prop}
variable {m n d e h k : ℕ} {a B γ C r q : ℝ}

variable (sym : Std.Symm E) (irr : ∀ i, ¬E i i)

theorem simple {X Y : Type*} [Fintype X] (R : X → Y → Prop) :
    distinct R ≤ Fintype.card X := by
  unfold distinct rows
  exact card_image_le.trans (card_le_univ _)

theorem at_most : (corona E sym irr 0 0).count ≤ 3^Fintype.card V := by
  rw [DistinctGraph.count_eq]
  simpa [Colour] using simple (Row E)

variable [Nonempty V]

theorem ceiling (eq : (corona E sym irr 0 0).count = 3^Fintype.card V)
    (K : Type*) [Field K] (x : ℝ) (low : 0 ≤ x) (cmp : 3^4 < 12*x^8) :
    ((corona E sym irr 0 0).count : ℝ) <
      ((corona E sym irr 0 0).cost K : ℝ) * x^(2*Fintype.card V) := by
  let G := corona E sym irr 0 0
  let N := Fintype.card V
  have bound : (12:ℝ)^N ≤ (G.cost K : ℝ)^4 := by
    exact_mod_cast CycleVolume.rank sym irr 0 0 eq K
  have large := pow_lt_pow_left₀ cmp (by positivity) (show N ≠ 0 from Fintype.card_pos.ne')
  change (G.count : ℝ) < (G.cost K : ℝ) * x^(2*N)
  have size : (G.count : ℝ) = 3^N := by exact_mod_cast eq
  rw [size]
  by_contra! h
  have bad := pow_le_pow_left₀ (by positivity) h 4
  rw [mul_pow,← pow_mul,show 2*N*4 = 8*N by ring,pow_mul x,← pow_mul (3:ℝ),mul_comm N,pow_mul (3:ℝ)] at bad
  rw [mul_pow] at large
  exact large.not_ge ((mul_le_mul_of_nonneg_right bound (by positivity)).trans bad)

theorem below (eq : (corona E sym irr 0 0).count = 3^Fintype.card V)
    (K : Type*) [Field K] :
    ((corona E sym irr 0 0).count : ℝ) <
      ((corona E sym irr 0 0).cost K : ℝ) * (127/100)^(2*Fintype.card V) :=
  ceiling sym irr eq K _ (by norm_num) (by norm_num)

end Mettapedia.Combinatorics.WitnessRigidity.NearlyFull
