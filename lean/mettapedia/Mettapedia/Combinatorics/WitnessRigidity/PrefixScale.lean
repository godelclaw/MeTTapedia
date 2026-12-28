import Mettapedia.Combinatorics.WitnessRigidity.PrefixSelection

/-!
# Explicit dimensions for polynomial lists measured in physical bits
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula.Scale
open Finset CrossRead ProbeProjection.Rows
open scoped Classical

noncomputable section

def labels (v : ℕ) := Nat.clog 2 (100*v)

def height (n : ℕ) := Nat.clog 2 n

def slots (v n : ℕ) := capacity v n (labels v) (height n)

abbrev Addresses (v n : ℕ) := Address (slots v n) (Fin (height n + 1))

def length (v n : ℕ) := slots v n * (height n + 2)

theorem bits (v n : ℕ) : Fintype.card (Addresses v n) = length v n := by
  simp [Addresses,Address,length,Fintype.card_option]

theorem tag_count {Y : Type*} [Fintype Y] :
    Fintype.card (Tag Y) ≤ Fintype.card Y + 4 := by
  let f : Tag Y → Y ⊕ Fin 4
    | .atom y => .inl y
    | .bit => .inr 0
    | .neg => .inr 1
    | .meet => .inr 2
    | .join => .inr 3
  have hf : Function.Injective f := by
    intro a b
    cases a <;> cases b <;> simp [f]
  simpa only [Fintype.card_sum,Fintype.card_fin] using Fintype.card_le_of_injective f hf

theorem headers {n : ℕ} (hn : 4 ≤ n) :
    Nonempty (Tag (Fin n) ↪ Bits (Fin (height n+1))) := by
  apply Function.Embedding.nonempty_of_card_le
  apply tag_count.trans
  rw [Fintype.card_fin]
  simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,pow_succ]
  have : n ≤ 2 ^ height n := Nat.le_pow_clog (by decide) _
  omega

theorem four_height {n : ℕ} (hn : 1 < n) :
    4 ^ height n ≤ 4 * n^2 := by
  have h : 2 ^ height n ≤ 2*n := by
    have hu := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn
    have hp := Nat.clog_pos (by decide : 1 < 2) hn
    unfold height
    calc
      _ = 2 ^ (Nat.clog 2 n).pred * 2 := by rw [← pow_succ]; congr 1; exact (Nat.succ_pred_eq_of_pos hp).symm
      _ ≤ _ := by omega
  calc
    _ = (2^height n)^2 := by rw [← pow_mul,Nat.mul_comm, pow_mul]; rfl
    _ ≤ (2*n)^2 := Nat.pow_le_pow_left h _
    _ = _ := by ring

theorem square_le_pow {l : ℕ} (hl : 4 ≤ l) : l^2 ≤ 2^l := by
  induction l,hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ 2 l]
    nlinarith

theorem size_mono {v n t k p : ℕ} (h : 4^k ≤ p) :
    capacity v n t k ≤ (1+n*3) +
      ((1+v*((1+100*((1+t*(3*p))+1))+1)) +
        (1+v*((1+100*((1+t*(3*p))+1))+4)) + 1) + 1 := by
  unfold capacity budget label_size
  gcongr

theorem slot_bound {v n : ℕ} (hv : 1 ≤ v) (hn : 4 ≤ n)
    (ht : 4 ≤ labels v) (hu : n ≤ (labels v)^2) :
    slots v n ≤ 3000 * v * (labels v)^5 := by
  have h4 : 4 ^ height n ≤ 4 * (labels v)^4 := by
    apply (four_height (by omega : 1 < n)).trans
    have he := Nat.pow_le_pow_left hu 2
    rw [← pow_mul] at he
    exact Nat.mul_le_mul_left 4 he
  let t := labels v
  have hp : 1 ≤ t^5 := Nat.one_le_pow _ _ (by omega)
  have he : n ≤ t^5 := hu.trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 5))
  have hvp : 1 ≤ v*t^5 := Nat.mul_pos hv hp
  have hn' := he.trans (Nat.le_mul_of_pos_left (t^5) hv)
  have hv' := Nat.le_mul_of_pos_right v hp
  apply (size_mono (v := v) (n := n) (t := t) h4).trans
  change _ ≤ 3000 * v * t^5
  unfold t at *
  nlinarith only [hn',hv',hvp]

theorem length_bound {v n : ℕ} (hv : 1 ≤ v) (hn : 4 ≤ n)
    (ht : 4 ≤ labels v) (hu : n ≤ (labels v)^2) :
    length v n ≤ 6000 * v * (labels v)^6 := by
  have hh : height n ≤ labels v := Nat.clog_le_of_le_pow (hu.trans (square_le_pow ht))
  calc
    _ ≤ (3000 * v * (labels v)^5) * (2 * labels v) :=
      Nat.mul_le_mul (slot_bound hv hn ht hu) (by omega)
    _ = _ := by ring

theorem large_label {v t : ℕ} (hv : 2^t ≤ v) : t ≤ labels v := by
  have h : (2 : ℕ)^t ≤ 2 ^ labels v :=
    hv.trans ((by omega : v ≤ 100*v).trans (Nat.le_pow_clog (by decide) _))
  by_contra! hbad
  exact (not_lt_of_ge h) (Nat.pow_lt_pow_right (by decide) hbad)

theorem exp_bound {v n : ℕ} (hv : 1 ≤ v) (hn : 4 ≤ n)
    (ht : 13 ≤ labels v) (hu : n ≤ (labels v)^2) :
    length v n ≤ 2 ^ (labels v * 8) := by
  have h₁ : v ≤ 2^labels v :=
    (by omega : v ≤ 100*v).trans (Nat.le_pow_clog (by decide) _)
  have h₂ : 6000 ≤ 2^labels v :=
    (by decide : 6000 ≤ 2^13).trans (Nat.pow_le_pow_right (by decide) ht)
  have h₃ : labels v ≤ 2^labels v := (Nat.lt_two_pow_self).le
  apply (length_bound hv hn (by omega) hu).trans
  calc
    _ ≤ (2^labels v) * (2^labels v) * (2^labels v)^6 :=
      Nat.mul_le_mul (Nat.mul_le_mul h₂ h₁) (Nat.pow_le_pow_left h₃ _)
    _ = _ := by rw [← pow_add,← pow_mul,← pow_add]; congr 1; ring

theorem polynomial_room {v n d K : ℕ} (hv : 1 ≤ v) (hn : 4 ≤ n)
    (ht : 13 ≤ labels v) (hu : n ≤ (labels v)^2)
    (hl : (8*d+3) * labels v ≤ n) (hK : K ≤ length v n ^ d) :
    K * 2^labels v * (2^labels v - 1) < 2^n := by
  have hb := hK.trans (Nat.pow_le_pow_left (exp_bound hv hn ht hu) _)
  apply lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_right _ hb)
    (Nat.sub_le (2^labels v) 1))
  rw [← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  nlinarith
end

end Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula.Scale
