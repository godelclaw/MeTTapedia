import Mettapedia.Combinatorics.WitnessRigidity.TripleSize

/-!
# An explicit threshold for every polynomial list size
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TripleCNF
open Finset CrossRead ProbeProjection SkipLaw
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {G : I → I → Prop} {r m D : ℕ}

def onset (E d : ℕ) := (E*(d+1))^(d+1)

theorem power_bound {n E d : ℕ} (he : 0 < E) (hn : onset E d ≤ n) :
    n^d ≤ 2^(n/E) := by
  let k := E * (d+1)
  have hk : 0 < k := by unfold k; positivity
  have ha : n ≤ k * 2^(n/k) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hk).mp Nat.lt_two_pow_self |>.le
  have hb : n/k * (d+1) ≤ n/E := by
    rw [Nat.le_div_iff_mul_le he,Nat.mul_assoc,Nat.mul_comm (d+1) E]
    exact Nat.div_mul_le_self n k
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hk (d+1))
  calc
    _ ≤ n*n^d := Nat.mul_le_mul_right _ hn
    _ = n^(d+1) := by rw [pow_succ']
    _ ≤ (k * 2^(n/k))^(d+1) := Nat.pow_le_pow_left ha _
    _ ≤ _ := by
      rw [mul_pow,← pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hb)

theorem poly_size {Y J : Type} [Fintype Y] [Fintype J] {n E d c : ℕ}
    (hy : Fintype.card Y ≤ c*n) (hj : Fintype.card J ≤ c*n) (hc : c ≤ n)
    (he : 0 < E) (hn : 10 + onset E (4*d) ≤ n) :
    size Y J ^ d ≤ 2^(n/E) := by
  have h₁ : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have h₂ : Nat.clog 2 c ≤ n := Nat.clog_le_of_le_pow (hc.trans Nat.lt_two_pow_self.le)
  have h₃ : 3*(Nat.clog 2 c + Nat.clog 2 n + 1) ≤ n*n := by
    have := Nat.mul_le_mul_right n (show 10 ≤ n by omega)
    omega
  have h₄ : size Y J ≤ n^4 := by
    apply (bit_bound hy hj).trans
    rw [Nat.mul_assoc,show n^4 = n*n*(n*n) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) h₃
  apply (Nat.pow_le_pow_left h₄ d).trans
  rw [← pow_mul]
  exact power_bound he (by omega)

theorem var_rows (ha : (arcs G).card ≤ 100 * Fintype.card I) (r : ℕ) :
    Fintype.card (Full G r (200*r)) ≤ Fintype.card (Rows I (200*r)) := by
  rw [variable_count,clauses]
  have hv := Nat.mul_le_mul_right r ha
  have hm := Nat.mul_le_mul_left (Fintype.card I * r)
    (show 1 ≤ 2^(200*r) by exact Nat.one_le_pow _ _ (by decide))
  ring_nf at hv hm ⊢
  omega

theorem var_large (hn : 64 ≤ Fintype.card I) (G : I → I → Prop) (r m : ℕ) :
    64 ≤ Fintype.card (Full G r m) := by
  rw [variable_count]
  exact hn.trans ((Nat.le_mul_of_pos_right _ (show 0 < 2^m by positivity)).trans
    ((Nat.le_mul_of_pos_right _ (Nat.succ_pos m)).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))))

end

end Mettapedia.Combinatorics.WitnessRigidity.TripleCNF
