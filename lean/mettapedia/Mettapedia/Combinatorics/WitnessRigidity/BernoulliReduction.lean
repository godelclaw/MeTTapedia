import Mettapedia.Combinatorics.WitnessRigidity.Digits
import Mettapedia.Combinatorics.WitnessRigidity.Evidence

/-!
# From one exact Bernoulli mass to the independent-set count

The bias of each observed coordinate is the same rational b/(a+b).
The size of the constructed code and the bound on the integer numerator
are explicit. A single rational answer suffices for the decoder.
The statements concern exact answers.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Binary

variable {a b k : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

def probability (a b : ℕ) (A : Finset (Finset I)) : ℚ :=
  partition A (bernoulli (fun _ => (b:ℚ) / (a+b:ℕ)))

theorem numerator_le (a b : ℕ) (A : Finset (Finset I)) :
    partition A (uniform a b) ≤ (a+b)^Fintype.card I := by
  calc
    _ ≤ partition (univ : Finset I).powerset (uniform a b) :=
      sum_le_sum_of_subset_of_nonneg (fun _ _ => mem_powerset.mpr (subset_univ _))
        (fun _ _ _ => Nat.zero_le _)
    _ = _ := by
      rw [partition_cube]
      simp [uniform,pins,add_comm]

theorem scale (A : Finset (Finset I)) (hp : 0 < a+b) :
    (↑(a+b:ℕ):ℚ)^Fintype.card I * probability a b A =
      (↑(partition A (uniform a b) : ℕ) : ℚ) := by
  have hn : (↑(a+b:ℕ):ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have he (v : F) : (↑(a+b:ℕ):ℚ) * (if v = 1 then (b:ℚ) / (a+b:ℕ)
      else 1 - (b:ℚ) / (a+b:ℕ)) = ((if v = 1 then b else a : ℕ):ℚ) := by
    split
    · rw [mul_div_cancel₀ _ hn]
    · rw [mul_sub,mul_one,mul_div_cancel₀ _ hn,Nat.cast_add,add_sub_cancel_right]
  unfold probability partition
  rw [mul_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro x _
  unfold mass
  rw [Nat.cast_prod,← card_univ,← prod_const,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => he (bit F i x)

/-- A probability of exactly one half per bit reduces to unweighted size. -/
theorem fair (A : Finset (Finset I)) :
    (2:ℚ)^Fintype.card I * probability 1 1 A = A.card := by
  have hh := scale A (by decide : 0 < 1+1)
  simpa [partition,mass,uniform] using hh

def repetitions (m : ℕ) := m/2+1

def fromProbability (m e a b : ℕ) (p : ℚ) :=
  let k := repetitions m
  let W := ((↑(a+b:ℕ):ℚ)^physical m e k * p).num.toNat
  decode m e k a b W

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem Edges.recover (G : Edges V E) (h : Bias a b) :
    fromProbability (Fintype.card V) (Fintype.card E) a b
      (probability a b (G.words (repetitions (Fintype.card V)))) = G.sets.card := by
  let k := repetitions (Fintype.card V)
  have he := scale (G.words k) (show 0 < a+b by have := h.pos₀; omega)
  rw [(sizes V E k).2] at he
  unfold fromProbability
  dsimp only
  rw [he,Rat.num_natCast,Int.toNat_natCast]
  exact G.decode h (by unfold repetitions; omega)

theorem Edges.size_bound (G : Edges V E) (a b : ℕ) (k : ℕ) :
    partition (G.words k) (uniform a b) ≤
      (a+b)^physical (Fintype.card V) (Fintype.card E) k := by
  rw [← (sizes V E k).2]
  exact numerator_le _ _ _

theorem Edges.fair (G : Edges V E) (k : ℕ) :
    (2:ℚ)^physical (Fintype.card V) (Fintype.card E) k *
    probability 1 1 (G.words k) = 2^latent (Fintype.card V) (Fintype.card E) k := by
  rw [← (sizes V E k).2,Binary.fair,(G.systematic k).card,(sizes V E k).1]
  simp

end Binary

end Mettapedia.Combinatorics.WitnessRigidity
