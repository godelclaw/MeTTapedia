import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Lucas
import Mettapedia.Combinatorics.WitnessRigidity.LayerPoint

/-!
# The characteristic in a layer separation problem

In characteristic q the first useful symmetric observation has
degree equal to the full q-part of the layer index.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Observation

variable {X ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  {p : X → Finset ι} {d k r : ℕ}

theorem cast_mod_eq {q : ℕ} [CharP K q] {x y : ℕ} (e : x ≡ y [MOD q]) : (x : K) = y := by
  have b (z : ℕ) : ((z%q : ℕ) : K) = z := by
    have c := congrArg (Nat.cast : ℕ → K) (Nat.mod_add_div z q)
    simpa [CharP.cast_eq_zero K q] using c
  rw [← b x,← b y,show x%q = y%q from e]

theorem lucas (q n t : ℕ) [Fact q.Prime] [CharP K q] :
    (n.choose t : K) = ((n%q).choose (t%q) : K) * ((n/q).choose (t/q) : K) := by
  rw [← Nat.cast_mul]
  exact cast_mod_eq (q := q) Choose.choose_modEq_choose_mod_mul_choose_div_nat

theorem initial_prime_power (q a b : ℕ) [hq : Fact q.Prime] [CharP K q] :
    InitialZeros K (q^a * b) (q^a) := by
  induction a with
  | zero => intro r hr hr'; simp at hr'; omega
  | succ a ih =>
    intro r hr hr'
    rw [pow_succ',mul_assoc,lucas q,Nat.mul_mod_right,Nat.mul_div_cancel_left _ hq.out.pos]
    by_cases hz : r%q = 0
    · have h := Nat.mod_add_div r q
      have pos : 0 < r / q := Nat.pos_of_ne_zero (fun e => by rw [hz,e] at h; simp at h; omega)
      have lt : r / q < q^a := by
        rw [pow_succ'] at hr'
        exact (Nat.div_lt_iff_lt_mul hq.out.pos).mpr (by rwa [Nat.mul_comm])
      rw [ih _ pos lt,mul_zero]
    rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hz),Nat.cast_zero,zero_mul]

theorem full_q_part (q : ℕ) [hq : Fact q.Prime] [CharP K q] (hk : k ≠ 0) :
    InitialZeros K k (q^k.factorization q) ∧ (k.choose (q^k.factorization q) : K) ≠ 0 := by
  have h := initial_prime_power (K := K) q (k.factorization q) (k/q^k.factorization q)
  rw [Nat.ordProj_mul_ordCompl_eq_self] at h
  have b := cast_mod_eq (K := K) (q := q) (Choose.choose_pow_mul_pow_mul_modEq_choose_nat
    (k := k.factorization q) (a := k/q^k.factorization q) (b := 1))
  rw [Nat.ordProj_mul_ordCompl_eq_self,Nat.mul_one,Nat.choose_one_right] at b
  exact ⟨h,by rw [b,Ne,CharP.cast_eq_zero_iff K q]; exact Nat.not_dvd_ordCompl hq.out hk⟩

theorem FullLayer.characteristic (q : ℕ) [hq : Fact q.Prime] [CharP K q]
    (h : FullLayer p k) (hk : k ≤ Fintype.card ι) (pos : 0 < k) :
    Exact (bits K p) (origin K p) (min (Fintype.card ι - k + 1) (q^k.factorization q)) := by
  obtain ⟨z,ne⟩ := full_q_part (K := K) q pos.ne'
  exact h.exact hk pos (Nat.pow_pos hq.out.pos) z ne

theorem FullLayer.prime (q : ℕ) [hq : Fact q.Prime] [CharP K q]
    (h : FullLayer p q) (hk : q ≤ Fintype.card ι) :
    Exact (bits K p) (origin K p) (min (Fintype.card ι - q + 1) q) :=
  h.exact hk hq.out.pos hq.out.pos
    (fun _ hr lt => (CharP.cast_eq_zero_iff K q _).mpr (hq.out.dvd_choose_self hr.ne' lt))
    (by simp)

theorem FullLayer.characteristic_zero [CharZero K] (h : FullLayer p k)
    (hk : k ≤ Fintype.card ι) (pos : 0 < k) :
    Exact (bits K p) (origin K p) 1 := by
  have b := h.exact (K := K) hk pos (Nat.zero_lt_succ 0)
    (fun r hr lt => False.elim (by omega)) (by simp [pos.ne'])
  rwa [min_eq_right (by omega)] at b

end Observation

end Mettapedia.Combinatorics.WitnessRigidity
