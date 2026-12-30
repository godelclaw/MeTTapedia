import Mettapedia.Combinatorics.WitnessRigidity.ArcSampleRate

/-!
# Frequency bounds for independent finite tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
open Finset
open scoped Classical

noncomputable section

variable {A U : Type*} [Fintype A] [Fintype U] {m b : ℕ}

omit [Fintype A] [Fintype U] in
theorem scaled_union [DecidableEq U] (S : Finset A) (B : A → Finset U)
    (h : ∀ i ∈ S, m * (B i).card ≤ b) :
    m * (S.biUnion B).card ≤ S.card * b := by
  apply (Nat.mul_le_mul_left m card_biUnion_le).trans
  rw [mul_sum]
  exact (sum_le_sum h).trans_eq (by simp)

variable [DecidableEq A]

def require (S : Finset A) (T : Finset U) : Finset (A → U) :=
  Fintype.piFinset (fun i => if i ∈ S then T else univ)

theorem mem_require {S : Finset A} {T : Finset U} {f : A → U} :
    f ∈ require S T ↔ ∀ i ∈ S, f i ∈ T := by
  simp only [require,Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  by_cases hi : i ∈ S <;> simp [hi]

theorem require_scaled (S : Finset A) (T : Finset U)
    (h : m * T.card ≤ Fintype.card U) :
    m^S.card * (require S T).card ≤ Fintype.card (A → U) := by
  have he (i : A) (_ : i ∈ univ) :
      (if i ∈ S then m else 1) * (if i ∈ S then T else univ).card ≤ Fintype.card U := by
    by_cases hi : i ∈ S <;> simp [hi,h]
  have hw := prod_le_prod' he
  rw [prod_mul_distrib,prod_ite_mem_eq S (fun _ => m),prod_const,prod_const,card_univ] at hw
  rwa [require,Fintype.card_piFinset,Fintype.card_fun]

def touches (T : Finset U) : Finset (A → U) :=
  univ.filter fun f => ∃ i, f i ∈ T

theorem mem_touches {T : Finset U} {f : A → U} :
    f ∈ touches T ↔ ∃ i, f i ∈ T := by simp [touches]

theorem on_any (T : Finset U) (h : m * T.card ≤ Fintype.card U) :
    m * (touches (A := A) T).card ≤
      Fintype.card A * Fintype.card (A → U) := by
  unfold touches
  have he : (univ.filter fun f : A → U => ∃ i, f i ∈ T) =
      univ.biUnion (fun i : A => require {i} T) := by
    ext f
    simp [mem_require]
  rw [he,← card_univ (α := A)]
  refine scaled_union univ (fun i : A => require {i} T) ?_
  intro i _
  simpa only [card_singleton,pow_one] using require_scaled ({i} : Finset A) T h

theorem geometric (a b k : ℕ) :
    (a+k*b)*a^k ≤ a*(a+b)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    have hh := Nat.mul_le_mul_right (a+b) ih
    nlinarith only [hh,Nat.zero_le (k*b*b*a^k)]

theorem half {a d k : ℕ} (hk : 0 < k) (h : a ≤ k*d) : 2*a^k ≤ (a+d)^k := by
  by_cases ha : a = 0
  · simp [ha,hk.ne']
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero ha)
  apply le_trans _ (geometric a d k)
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

def misses (T : Finset U) : Finset (A → U) :=
  univ.filter fun f => ¬∃ i, f i ∈ T

theorem mem_misses {T : Finset U} {f : A → U} :
    f ∈ misses T ↔ ¬∃ i, f i ∈ T := by simp [misses]

theorem miss_all (T : Finset U) (hk : 0 < m) (h : Fintype.card U ≤ m*T.card) :
    2^b * (misses (A := Fin (m*b)) T).card ≤
      Fintype.card (Fin (m*b) → U) := by
  have he : misses (A := Fin (m*b)) T =
      Fintype.piFinset (fun _ : Fin (m*b) => univ \ T) := by
    ext f
    simp [mem_misses,Fintype.mem_piFinset]
  rw [he,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fun,Fintype.card_fin,
    pow_mul,pow_mul,← mul_pow]
  apply Nat.pow_le_pow_left
  have hh := card_sdiff_add_card_eq_card (subset_univ T)
  rw [card_univ] at hh
  exact (half hk (by omega : (univ \ T).card ≤ m*T.card)).trans_eq (by rw [hh])

end

end Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
