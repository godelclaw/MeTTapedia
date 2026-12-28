import Mettapedia.Combinatorics.WitnessRigidity.GapCoordinates
import Mettapedia.Combinatorics.WitnessRigidity.TripleSelector

/-!
# Exact bit length for the local clause construction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TripleCNF
open Finset CrossRead ProbeProjection SkipLaw RereadGap
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {G : I → I → Prop} {r m D : ℕ}

def scale (r : ℕ) := 2 + 100*r + 2^(200*r) * (1 + 3*(200*r))

abbrev Names (Y : Type) [Fintype Y] := Fin (Nat.clog 2 (Fintype.card Y))

def size (Y J : Type) [Fintype Y] [Fintype J] := Fintype.card (Address J (Names Y))

theorem size_eq (Y J : Type) [Fintype Y] [Fintype J] :
    size Y J = Fintype.card J * 3 * (Nat.clog 2 (Fintype.card Y) + 1) := by
  simp only [size,Address,Names,Fintype.card_prod,Fintype.card_fin,Fintype.card_option,mul_assoc]

theorem names (Y : Type) [Fintype Y] : Nonempty (Y ↪ Bits (Names Y)) :=
  Function.Embedding.nonempty_of_card_le (bit_capacity _)

theorem variable_count (G : I → I → Prop) (r m : ℕ) :
    Fintype.card (Full G r m) =
      (arcs G).card * r + Fintype.card I * 2^m * (m+1) + 1 := by
  simp only [Full,Var,EdgeBit,Feature,Word,Bits,mul_assoc,Fintype.card_prod,
    Fintype.card_option,Fintype.card_sum,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,Fintype.card_coe]

theorem clauses (I : Type) [Fintype I] (m : ℕ) :
    Fintype.card (Rows I m) = 1 + Fintype.card I * 2^m * (1 + m*3) + Fintype.card I := by
  simp [Rows,Clauses,Word,Bits,mul_assoc]

theorem count_bounds (ha : (arcs G).card ≤ 100 * Fintype.card I)
    (hi : 0 < Fintype.card I) (r : ℕ) :
    Fintype.card (Full G r (200*r)) ≤ scale r * Fintype.card I ∧
    Fintype.card (Rows I (200*r)) ≤ scale r * Fintype.card I := by
  rw [variable_count,clauses,scale]
  have hv := Nat.mul_le_mul_right r ha
  have hw := Nat.mul_le_mul_left (Fintype.card I * 2^(200*r))
    (show 200*r+1 ≤ 1 + 3*(200*r) by omega)
  constructor
  · apply (Nat.add_le_add (Nat.add_le_add hv hw) (show 1 ≤ Fintype.card I from hi)).trans
    ring_nf
    omega
  · ring_nf
    omega

theorem bit_bound {Y J : Type} [Fintype Y] [Fintype J] {c n : ℕ}
    (hy : Fintype.card Y ≤ c*n) (hj : Fintype.card J ≤ c*n) :
    size Y J ≤ c*n*3*(Nat.clog 2 c + Nat.clog 2 n + 1) := by
  have hh : Nat.clog 2 (Fintype.card Y) ≤ Nat.clog 2 c + Nat.clog 2 n := by
    refine Nat.clog_le_of_le_pow (hy.trans ?_)
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)
  rw [size_eq]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hj) (Nat.add_le_add_right hh _)

theorem pattern_bound (D : ℕ) :
    2^(200*shortWidth D) ≤ (1600*gapDenominator D)^200 := by
  have hh : 1 < 800*gapDenominator D := by unfold gapDenominator; omega
  have hp : 0 < shortWidth D := Nat.clog_pos (by decide) hh
  have hl : 2^(shortWidth D).pred < 800*gapDenominator D :=
    Nat.pow_pred_clog_lt_self (by decide) hh
  have hu : 2^shortWidth D ≤ 1600*gapDenominator D := by
    rw [← Nat.succ_pred_eq_of_pos hp,pow_succ]
    omega
  rw [Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left hu _

end

end Mettapedia.Combinatorics.WitnessRigidity.TripleCNF
