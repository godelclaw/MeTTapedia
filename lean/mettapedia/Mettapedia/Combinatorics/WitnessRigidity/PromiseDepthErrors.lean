import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthTable

/-!
# Simultaneous failure bounds on an entire promise
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {m k w n : ℕ} {ε η x y : ℝ}

open SelectiveBank

def falseAlarm (m k w : ℕ) (D : Finset I) : Finset (Table I m k w) :=
  require univ (touches (faces w D))

def dropOut (m k w : ℕ) (D : Finset I) : Finset (Table I m k w) :=
  touches (SelectiveBank.misses (faces w D))

omit [DecidableEq I] in
theorem falseAlarm_le (D : Finset I) (hm : 0 < m) (hk : 0 < k)
    (h : 2*(m*k)*D.card^w ≤ Fintype.card I ^ w) :
    2^k * (falseAlarm m k w D).card ≤ Fintype.card (Table I m k w) := by
  have ht := on_any (A := Fin (m*k)) (m := 2*(m*k)) (faces w D)
    (by simpa [faces_card,Fintype.card_fun] using h)
  rw [Fintype.card_fin,mul_comm 2, mul_assoc] at ht
  have he := require_scaled (univ : Finset (Fin k)) _
    (Nat.le_of_mul_le_mul_left ht (by positivity))
  rwa [card_univ,Fintype.card_fin] at he

omit [DecidableEq I] in
theorem dropOut_le (D : Finset I) (hm : 0 < m)
    (h : Fintype.card I ^ w ≤ m*D.card^w) :
    2^k * (dropOut m k w D).card ≤ k * Fintype.card (Table I m k w) := by
  have ht := miss_all (b := k) (faces w D) hm
    (by simpa [faces_card,Fintype.card_fun] using h)
  simpa only [dropOut,Table,Fintype.card_fin] using on_any (A := Fin k) _ ht

def errorSet (m k w : ℕ) (ε η : ℝ) (x : Bits I) : Finset (Table I m k w) :=
  (if (weight x : ℝ) ≤ ε*Fintype.card I then falseAlarm m k w (positives x) else ∅) ∪
  (if (misses x : ℝ) ≤ η*Fintype.card I then dropOut m k w (positives x) else ∅)

theorem avoids {f : Table I m k w}
    (h : ∀ x, f ∉ errorSet m k w ε η x) :
    Computes (terms f) (layer m) ε η := by
  constructor
  · intro x hx ha
    apply h x
    apply mem_union_left
    rw [ite_eq_left hx]
    exact mem_require.mpr fun i _ => mem_touches.mpr ((table_dnf f x i).mp (ha i))
  intro x hx i
  rw [table_dnf]
  by_contra hn
  apply h x
  apply mem_union_right
  rw [ite_eq_left hx]
  exact mem_touches.mpr ⟨i,mem_misses.mpr hn⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
