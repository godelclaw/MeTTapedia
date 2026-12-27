import Mettapedia.Combinatorics.WitnessRigidity.IntegralSectionDesign

/-!
# Equal multiplicities attain the trace bound on every alphabet
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
open Finset SignedMarginal
open LocalDistribution (Agrees)
open scoped Classical

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → ℤ}
variable {F : Visible V}

noncomputable section

theorem load_filter (m : (V → A) → ℕ) (a : V → A) :
    loadAt m a = ∑ d ∈ univ with Opposite a d, (m d : ℤ) := by
  rw [loadAt,sum_filter]
  exact sum_congr rfl fun d _ => by rw [opp_comm d a]; split <;> simp

theorem uniform_load (b : ℕ) (a : V → A) :
    loadAt (fun _ => b) a = (((Fintype.card A - 1) ^ Fintype.card V : ℕ) : ℤ) * b := by
  rw [load_filter,sum_const,nsmul_eq_mul,opp_count]

theorem uniform_total (b : ℕ) :
    total (V := V) (A := A) (fun _ => b) = (Fintype.card A : ℤ) ^ Fintype.card V * b := by
  rw [total,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Nat.cast_pow]

theorem uniform [Nonempty V] [Nonempty A] (d : V → A) (b : ℕ) :
    let M := (Fintype.card A : ℤ) ^ Fintype.card V
    let H := (((Fintype.card A - 1) ^ Fintype.card V : ℕ) : ℤ)
    Best V A (M * b) (M * b + slope (Fintype.card V) * (H * b)) := by
  intro M H
  have hp : 0 < M := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have he : total (V := V) (A := A) (fun _ => b) = M * b := uniform_total b
  rw [← he]
  refine certificate _ d (fun a => (uniform_load b a).le) ?_
  rw [he]
  change (H * b - 1) * M < M * b * H
  rw [sub_mul,one_mul,mul_comm (H * b),← mul_assoc,mul_right_comm M H]
  exact sub_lt_self _ hp

/-- After normalization, the uniform choice gives a lower bound
valid for any integer scale and hence for rational additive maps. -/
theorem rational_lower [Nonempty V] (d : V → A) {D C : ℤ}
    (h : Feasible V A D C) :
    (Fintype.card A : ℤ) ^ Fintype.card V * D +
      slope (Fintype.card V) * (D * (((Fintype.card A - 1) ^ Fintype.card V : ℕ) : ℤ)) ≤
    (Fintype.card A : ℤ) ^ Fintype.card V * C := by
  obtain ⟨P,hp,hl⟩ := h
  have hc (a : V → A) : D + slope (Fintype.card V) * deficit D P a ≤ C :=
    (hp.column a).trans (budget_iff.mp hl a)
  have he := sum_le_sum (s := univ) (fun a _ => hc a)
  rwa [sum_add_distrib,← mul_sum,hp.total d,sum_const,sum_const,
    card_univ,nsmul_eq_mul,nsmul_eq_mul,Fintype.card_fun,Nat.cast_pow] at he

end

end Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
