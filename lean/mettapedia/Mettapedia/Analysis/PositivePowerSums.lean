import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.LinearCombination

/-!
# Comparing a positive spectrum with a finite list by power sums

The total mass of a summable list is its first power sum. There is no
zeroth moment hypothesis. A nonnegative polynomial vanishing on the
reference list bounds the error at higher powers. Raising small roots
to a threshold also controls the number of large weights, including
repeated weights.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.Analysis.PositivePowerSums

open Finset

variable {ι J L : Type*} [Fintype J] {u : ι → ℝ} {v : J → ℝ}

/-- The comparison includes summability on the possibly infinite side. -/
def Test (u : ι → ℝ) (v : J → ℝ) (f : ℝ → ℝ) (d : ℝ) : Prop :=
  Summable (fun i => f (u i)) ∧ |(∑' i, f (u i)) - ∑ j, f (v j)| ≤ d

def Powers (u : ι → ℝ) (v : J → ℝ) (n : ℕ) (d : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n → Test u v (fun x => x ^ k) d

variable {d e : ℝ} {f g : ℝ → ℝ}

theorem Test.mono (h : Test u v f d) (he : d ≤ e) : Test u v f e :=
  ⟨h.1,h.2.trans he⟩

theorem Test.sub (h : Test u v f d) (k : Test u v g e) :
    Test u v (fun x => f x - g x) (d + e) := by
  refine ⟨h.1.sub k.1, ?_⟩
  rw [h.1.tsum_sub k.1, sum_sub_distrib,
    sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add h.2 k.2)

private theorem test_three {p : ℝ → ℝ} {a : ℝ}
    (h : Test u v f d) (k : Test u v g d) (l : Test u v p d)
    (ha : a ∈ Set.Icc (0:ℝ) 1) :
    Test u v (fun x => f x - 2*a*g x + a^2*p x) (4*d) := by
  have ha0 := ha.1
  have hs := k.1.mul_left (2*a)
  have ht := l.1.mul_left (a^2)
  refine ⟨(h.1.sub hs).add ht, ?_⟩
  rw [(h.1.sub hs).tsum_add ht, h.1.tsum_sub hs,
    tsum_mul_left, tsum_mul_left, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, ← mul_sum]
  have h0 := (abs_nonneg _).trans h.2
  have h2 := abs_le.mp k.2
  have h3 := abs_le.mp l.2
  have hi : 0 ≤ 2*a := by positivity
  have hl := mul_le_mul_of_nonneg_right ha.2 h0
  have hm := mul_le_mul_of_nonneg_right (pow_le_one₀ ha0 ha.2 (n := 2)) h0
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h.2).1,(abs_le.mp h.2).2,
    mul_le_mul_of_nonneg_left h2.1 hi, mul_le_mul_of_nonneg_left h2.2 hi,
    mul_le_mul_of_nonneg_left h3.1 (sq_nonneg a), mul_le_mul_of_nonneg_left h3.2 (sq_nonneg a),
    hl, hm, h0]

def vanish (w : L → ℝ) (s : Finset L) (x : ℝ) : ℝ := ∏ j ∈ s, (x - w j)^2

theorem vanish_nonneg (w : L → ℝ) (s : Finset L) (x : ℝ) : 0 ≤ vanish w s x :=
  prod_nonneg (fun _ _ => sq_nonneg _)

theorem vanish_entry (j : J) : vanish v univ (v j) = 0 := by
  apply prod_eq_zero (mem_univ j)
  simp

private theorem factor [DecidableEq L] (w : L → ℝ) {j : L} {s : Finset L} (hj : j ∉ s) (x : ℝ) :
    vanish w (insert j s) x = (x - w j)^2 * vanish w s x :=
  prod_insert hj

variable {w : L → ℝ} {s : Finset L}

theorem Powers.weighted (hw : ∀ j, w j ∈ Set.Icc (0:ℝ) 1)
    {k : ℕ} (hk : 1 ≤ k) (h : Powers u v (k + 2*s.card) d) :
    Test u v (fun x => x^k * vanish w s x) (4^s.card * d) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simpa [vanish] using h k hk (by simp)
  | @insert j s hj ih =>
    rw [card_insert_of_notMem hj] at h ⊢
    have hr (m : ℕ) (hm : k ≤ m) (hm' : m ≤ k+2) :
        Test u v (fun x => x^m * vanish w s x) (4^s.card * d) :=
      ih (hk.trans hm) (fun l hl hl' => h l hl (by omega))
    have ht := test_three (hr (k+2) (by omega) le_rfl) (hr (k+1) (by omega) (by omega))
      (hr k le_rfl (by omega)) (hw j)
    convert ht using 1
    · funext x
      rw [factor w hj, pow_add, pow_add]
      ring
    · ring

private theorem zero_test (hd : 0 ≤ d) : Test u v (fun _ => 0) d := by
  simp [Test, hd]

theorem Powers.centered (hw : ∀ j, w j ∈ Set.Icc (0:ℝ) 1) (hd : 0 ≤ d)
    (h : Powers u v (2*s.card) d) :
    Test u v (fun x => vanish w s x - vanish w s 0) (4^s.card * d) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [vanish] using zero_test (u := u) (v := v) hd
  | @insert j s hj ih =>
    rw [card_insert_of_notMem hj] at h ⊢
    have hr (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 2) :
        Test u v (fun x => x^m * vanish w s x) (4^s.card * d) :=
      Powers.weighted hw hm (fun l hl hl' => h l hl (by omega))
    have ht := test_three (hr 2 (by decide) le_rfl) (hr 1 le_rfl (by decide))
      (ih (fun l hl hl' => h l hl (by omega))) (hw j)
    convert ht using 1
    · funext x
      rw [factor w hj, factor w hj]
      ring
    · ring

theorem Powers.remainder (hw : ∀ j, w j ∈ Set.Icc (0:ℝ) 1) (hd : 0 ≤ d)
    {k : ℕ} (hk : 1 ≤ k) (h : Powers u v (k + 2*s.card - 1) d) :
    Test u v (fun x => x^k * vanish w s x - x^(k+2*s.card)) (4^s.card * d) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simpa [vanish] using zero_test (u := u) (v := v) hd
  | @insert j s hj ih =>
    rw [card_insert_of_notMem hj] at h ⊢
    have hr (m : ℕ) (hm : k ≤ m) (hm' : m ≤ k+1) :
        Test u v (fun x => x^m * vanish w s x) (4^s.card * d) :=
      Powers.weighted hw (hk.trans hm) (fun l hl hl' => h l hl (by omega))
    have h2 := ih (k := k+2) (by omega) (fun l hl hl' => h l hl (by omega))
    have ht := test_three h2 (hr (k+1) (by omega) le_rfl) (hr k le_rfl (by omega)) (hw j)
    convert ht using 1
    · funext x
      rw [factor w hj, show k + 2*(s.card+1) = k+2+2*s.card by omega,
        pow_add x k 2, pow_add x k 1]
      ring
    · ring

variable {m : ℕ}

theorem Powers.restrict (h : Powers u v m d) {n : ℕ} (hn : n ≤ m) :
    Powers u v n d := fun k hk hk' => h k hk (hk'.trans hn)

theorem Powers.mono (h : Powers u v m d) (he : d ≤ e) :
    Powers u v m e := fun k hk hk' => (h k hk hk').mono he

theorem Powers.cost (hv : ∀ j, v j ∈ Set.Icc (0:ℝ) 1)
    (h : Powers u v (2*Fintype.card J+1) d) :
    Summable (fun i => u i * vanish v univ (u i)) ∧
    ∑' i, u i * vanish v univ (u i) ≤ 4^Fintype.card J * d := by
  have ht := Powers.weighted (s := univ) hv (k := 1) le_rfl (u := u) (v := v) (d := d)
    (by simpa [add_comm] using h)
  simp only [pow_one, card_univ, Test, vanish_entry, mul_zero, sum_const_zero, sub_zero] at ht
  exact ⟨ht.1,(le_abs_self _).trans ht.2⟩

private theorem weighted_high {M : ℝ} (hM : 1 ≤ M) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) M)
    (hv : ∀ j, v j ∈ Set.Icc (0:ℝ) 1) (h : Powers u v (2*Fintype.card J+1) d)
    {k H : ℕ} (hk : 1 ≤ k) (hle : k ≤ H) :
    Test u v (fun x => x^k * vanish v univ x) (M^H * (4^Fintype.card J * d)) := by
  obtain ⟨hs,hb⟩ := h.cost hv
  have hn (i) := mul_nonneg (pow_nonneg (hu i).1 k) (vanish_nonneg v univ (u i))
  have hi (i) : u i ^ k * vanish v univ (u i) ≤ M^H * (u i * vanish v univ (u i)) := by
    rw [← mul_assoc, ← Nat.sub_add_cancel hk, pow_succ]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hu i).1)
      (vanish_nonneg _ _ _)
    exact (pow_le_pow_left₀ (hu i).1 (hu i).2 _).trans (pow_le_pow_right₀ hM (by omega))
  have ht := Summable.of_nonneg_of_le hn hi (hs.mul_left (M^H))
  refine ⟨ht, ?_⟩
  simp only [vanish_entry, mul_zero, sum_const_zero, sub_zero, abs_of_nonneg (tsum_nonneg hn)]
  exact (ht.tsum_le_tsum hi (hs.mul_left (M^H))).trans
    (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hb (zero_le_one.trans (one_le_pow₀ hM)))

/-- The order through which the approximation is extended is fixed
before the list or accuracy. No inverse spacing appears. -/
theorem Powers.extend {M : ℝ} (hM : 1 ≤ M) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) M)
    (hv : ∀ j, v j ∈ Set.Icc (0:ℝ) 1) (hd : 0 ≤ d)
    (h : Powers u v (2*Fintype.card J+1) d) (H : ℕ) :
    Powers u v H ((2*M^H*4^Fintype.card J)^H * d) := by
  let B := 2*M^H*4^Fintype.card J
  have hm : 1 ≤ M^H := one_le_pow₀ hM
  have hb : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hm) (one_le_pow₀ (by norm_num))
  suffices hi : ∀ l ≤ H, Powers u v l (B^l*d) from hi H le_rfl
  intro l
  induction l with
  | zero => intro _ k hk hk'; omega
  | succ l ih =>
    intro hl
    have hc : d ≤ B^l*d := le_mul_of_one_le_left hd (one_le_pow₀ hb)
    have hnext : B^l*d ≤ B^(l+1)*d := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hb (Nat.le_succ l)) hd
    by_cases hz : l+1 ≤ 2*Fintype.card J+1
    · exact (h.restrict hz).mono (hc.trans hnext)
    have he := ih (Nat.le_of_succ_le hl)
    intro k hk hk'
    rcases (Nat.le_succ_iff.mp hk') with hkle | rfl
    · exact (he k hk hkle).mono hnext
    let j := l+1-2*Fintype.card J
    have hj : 1 ≤ j := by unfold j; omega
    have eq : j+2*(univ : Finset J).card = l+1 := by rw [card_univ]; unfold j; omega
    have hf := weighted_high hM hu hv h hj (by omega : j ≤ H)
    have hr := Powers.remainder (s := univ) hv (hd.trans hc) hj (u := u) (v := v)
      (by rw [eq]; exact he)
    rw [eq,card_univ] at hr
    have hg := hf.sub hr
    simp only [sub_sub_cancel] at hg
    apply hg.mono
    rw [pow_succ]
    have hn : 0 ≤ 4^Fintype.card J * (B^l*d) := by
      exact mul_nonneg (by positivity) (hd.trans hc)
    have h0 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc
      (show 0 ≤ (4:ℝ)^Fintype.card J by positivity)) ((by norm_num : (0:ℝ) ≤ 1).trans hm)
    have h1 := le_mul_of_one_le_left hn hm
    change _ ≤ B^l * (2*M^H*4^Fintype.card J) * d
    linarith only [h0,h1]

/-- Every spectral weight lies near zero or near a root. -/
theorem Powers.near (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, v j ∈ Set.Icc (0:ℝ) 1)
    (h : Powers u v (2*Fintype.card J+1) d) {r : ℝ} (hr : 0 < r)
    (hs : 4^Fintype.card J*d < r^(2*Fintype.card J+1)) (i : ι) :
    u i ≤ r ∨ ∃ j, |u i - v j| ≤ r := by
  by_contra! hfar
  obtain ⟨ht,hc⟩ := h.cost hv
  have he := ht.le_tsum i (fun j _ => mul_nonneg (hu j) (vanish_nonneg _ _ _))
  apply (not_le_of_gt hs) ((le_trans ?_ he).trans hc)
  have hl : ∏ _j : J, r^2 ≤ vanish v univ (u i) := by
    refine prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun j _ => ?_)
    exact sq_le_sq.mpr (by rw [abs_of_pos hr]; exact (hfar.2 j).le)
  rw [prod_const,card_univ, ← pow_mul] at hl
  rw [pow_succ, mul_comm]
  exact mul_le_mul hfar.1.le hl (by positivity) (hu i)

/-- The large weights are counted with multiplicity. There is no
factor depending on the cardinality of the source spectrum. -/
theorem Powers.count (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, v j ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 ≤ d) (h : Powers u v (2*Fintype.card J+1) d)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hs : 2 * (4^Fintype.card J*d) < r * (r/2)^(2*Fintype.card J))
    (I : Finset ι) (hi : ∀ i ∈ I, r < u i) : I.card ≤ Fintype.card J := by
  classical
  let w (j : J) := max (v j) (r/2)
  have hw (j) : w j ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(hv j).1.trans (le_max_left _ _), max_le (hv j).2 (by linarith)⟩
  let C := vanish w univ 0
  have hc : (r/2)^(2*Fintype.card J) ≤ C := by
    rw [pow_mul, ← card_univ, ← prod_const]
    refine prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun j _ => ?_)
    rw [zero_sub, neg_sq]
    exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
  have hn : 0 ≤ C := vanish_nonneg _ _ _
  have he := Powers.centered (s := univ) hw hd
    (h.restrict (show 2*(univ : Finset J).card ≤ 2*Fintype.card J+1 by simp))
  rw [card_univ] at he
  let f (z : ℝ) := vanish w univ z - C
  have hl (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ r) : f z ≤ 0 := by
    refine sub_nonpos.mpr (prod_le_prod₀ (fun _ _ => sq_nonneg _) fun j _ => ?_)
    rw [sq_le_sq,zero_sub,abs_neg,abs_of_nonneg (hw j).1]
    have := show r/2 ≤ w j from le_max_right _ _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hb (z : ℝ) (hz : r < z) : r * vanish w univ z ≤ z * vanish v univ z := by
    refine mul_le_mul hz.le ?_ (vanish_nonneg _ _ _) (hr.trans hz).le
    apply prod_le_prod₀ (fun _ _ => sq_nonneg _)
    intro j _
    by_cases hj : r/2 ≤ v j
    · simp [w,max_eq_left hj]
    · rw [show w j = r/2 from max_eq_right (not_le.mp hj).le]
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
  obtain ⟨hcost,hbound⟩ := h.cost hv
  have hp (i) : 0 ≤ u i * vanish v univ (u i) - r * f (u i) := by
    rcases le_or_gt (u i) r with hle | hgt
    · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hr.le (hl _ (hu i) hle)).trans
        (mul_nonneg (hu i) (vanish_nonneg _ _ _)))
    · unfold f
      linarith only [hb _ hgt,mul_nonneg hr.le hn]
  have hlim : I.card * (r*C) ≤ 4^Fintype.card J*d -
      r * (∑' i, f (u i)) := by
    have hh := hcost.sub (he.1.mul_left r)
    have hsum := hh.sum_le_tsum I (fun i _ => hp i)
    rw [hcost.tsum_sub (he.1.mul_left r),tsum_mul_left] at hsum
    refine le_trans ?_ (hsum.trans (sub_le_sub hbound le_rfl))
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum (fun i hi' => ?_)
    change r*C ≤ u i * vanish v univ (u i) - r * f (u i)
    unfold f
    linarith only [hb _ (hi i hi')]
  have hlow : -(Fintype.card J : ℝ)*C ≤ ∑ j, f (v j) := by
    simp only [f,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    linarith only [sum_nonneg (s := univ) (fun j _ => vanish_nonneg w univ (v j))]
  have hadd : -(4^Fintype.card J*d) ≤ (∑' i, f (u i)) - ∑ j, f (v j) := (abs_le.mp he.2).1
  by_contra! hf
  have hlt : (Fintype.card J : ℝ) + 1 ≤ I.card := by exact_mod_cast hf
  have hb' : 0 ≤ 4^Fintype.card J*d := by positivity
  linarith only [hs,hlim,mul_le_mul_of_nonneg_left hlow hr.le,
    mul_le_mul_of_nonneg_left hadd hr.le, mul_le_mul_of_nonneg_left hc hr.le,
    mul_le_mul_of_nonneg_right hr' hb',mul_le_mul_of_nonneg_right hlt (mul_nonneg hr.le hn)]

/-- A unit reference weight requires an actual weight close to one.
The finite set may contain arbitrary additional small weights up to
the stated rank. -/
theorem Powers.leading (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, v j ∈ Set.Icc (0:ℝ) 1)
    (hj : ∃ j, v j = 1) (hd : 0 ≤ d)
    (h : Powers u v (4*Fintype.card J+2) d)
    {r M : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hm : ∑' i, u i ≤ M)
    (hs : M * r^(2*Fintype.card J+1) + 4^Fintype.card J*d < r^(2*Fintype.card J))
    (I : Finset ι) (hI : I.card ≤ Fintype.card J)
    (hi : ∀ i, r < u i → i ∈ I) : ∃ i, 1-r ≤ u i := by
  classical
  by_contra! hsmall
  have hw (i) : u i ∈ Set.Icc (0:ℝ) 1 := ⟨hu i, by linarith [hsmall i]⟩
  let k := 2*Fintype.card J+1
  have hc := Powers.weighted (s := I) (k := k+1) hw (by omega)
    (h.restrict (show k+1+2*I.card ≤ 4*Fintype.card J+2 by unfold k; omega))
  obtain ⟨j,hj⟩ := hj
  have hlo : r^(2*Fintype.card J) ≤ ∑ j, (v j)^(k+1) * vanish u I (v j) := by
    refine le_trans ?_ (single_le_sum (f := fun j => (v j)^(k+1)*vanish u I (v j))
      (fun j _ => mul_nonneg (pow_nonneg (hv j).1 _) (vanish_nonneg _ _ _)) (mem_univ j))
    rw [hj,one_pow,one_mul]
    refine le_trans (pow_le_pow_of_le_one hr.le hr'
      (show 2*I.card ≤ 2*Fintype.card J by omega)) ?_
    rw [pow_mul, ← prod_const]
    apply prod_le_prod₀ (fun _ _ => sq_nonneg _)
    intro i _
    exact pow_le_pow_left₀ hr.le (by linarith [hsmall i]) _
  have hb (i) : (u i)^(k+1) * vanish u I (u i) ≤ u i * r^k := by
    by_cases hmem : i ∈ I
    · have he : vanish u I (u i) = 0 := prod_eq_zero hmem (by simp)
      rw [he,mul_zero]
      exact mul_nonneg (hu i) (pow_nonneg hr.le _)
    have hlt : u i ≤ r := le_of_not_gt (fun h => hmem (hi i h))
    have hz : vanish u I (u i) ≤ 1 := by
      apply prod_le_one₀ (fun _ _ => sq_nonneg _)
      intro l _
      have ha : |u i - u l| ≤ 1 := abs_le.mpr
        ⟨by linarith [(hw i).1,(hw l).2], by linarith [(hw i).2,(hw l).1]⟩
      simpa using pow_le_one₀ (abs_nonneg _) ha (n := 2)
    rw [pow_succ']
    exact (mul_le_of_le_one_right (mul_nonneg (hu i) (pow_nonneg (hu i) _)) hz).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hu i) hlt k) (hu i))
  have hsumm : Summable u := by
    simpa using (h 1 le_rfl (by omega)).1
  have hhi := hc.1.tsum_le_tsum hb (hsumm.mul_right (r^k))
  rw [tsum_mul_right] at hhi
  have hc' := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hI) hd
  have he := (abs_le.mp hc.2).1
  change M * r^k + _ < _ at hs
  linarith only [hs,hlo,hhi,hc',he,mul_le_mul_of_nonneg_right hm (pow_nonneg hr.le k)]

/-- A continuous weight starting near zero cannot follow a finite
collection of decreasing targets to a value far above zero. No
continuous assignment of a matching target is assumed. -/
theorem crossing {g : ℝ → ℝ} {a b r : ℝ} {w : J → ℝ → ℝ} (hab : a ≤ b) (hr : 0 < r)
    (hg : ContinuousOn g (Set.Icc a b)) (ha : g a ≤ r)
    (hw : ∀ j, AntitoneOn (w j) (Set.Icc a b))
    (hf : ∀ t ∈ Set.Icc a b, g t ≤ r ∨ ∃ j, |g t - w j t| ≤ r) :
    g b < 3 * ((Fintype.card J : ℝ)+1) * r := by
  classical
  by_contra! h
  let L := Fin (Fintype.card J + 1)
  let c (i : L) : ℝ := 3 * ((i.val : ℝ)+1) * r
  have hc (i : L) : r < c i ∧ c i ≤ g b := by
    have hi : (i.val : ℝ) ≤ Fintype.card J := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    unfold c
    constructor
    · nlinarith [show 0 ≤ (i.val : ℝ) by positivity]
    · exact le_trans (by gcongr) h
  have hex (i : L) : ∃ t ∈ Set.Icc a b, g t = c i ∧
      ∀ y ∈ Set.Icc a b, c i ≤ g y → t ≤ y := by
    let S := Set.Icc a b ∩ g ⁻¹' Set.Ici (c i)
    have hcomp : IsCompact S := by
      have hh := IsClosed.isCompact (isClosed_Ici (a := c i) |>.preimage
        (continuousOn_iff_continuous_domRestrict.mp hg))
      have hc := hh.image continuous_subtype_val
      rw [show (Set.Icc a b).domRestrict g = g ∘ Subtype.val from rfl, Set.preimage_comp,
        Subtype.image_preimage_coe] at hc
      exact hc
    obtain ⟨t,ht,htmin⟩ := hcomp.exists_isMinOn
      ⟨b,Set.right_mem_Icc.mpr hab,(hc i).2⟩ continuous_id.continuousOn
    refine ⟨t,ht.1,?_,fun y hy hy' => htmin ⟨hy,hy'⟩⟩
    obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc ht.1.1
      (hg.mono (Set.Icc_subset_Icc le_rfl ht.1.2))
      (show c i ∈ Set.Icc (g a) (g t) from ⟨ha.trans (hc i).1.le,ht.2⟩)
    have hty : t ≤ y := htmin ⟨⟨hy.1,hy.2.trans ht.1.2⟩,le_of_eq hy'.symm⟩
    rwa [hty.antisymm hy.2]
  choose t ht he htmin using hex
  have hwit (i : L) : ∃ j, |c i - w j (t i)| ≤ r := by
    rw [← he i]
    exact (hf (t i) (ht i)).resolve_left (by rw [he]; exact (hc i).1.not_ge)
  choose f hmatch using hwit
  have hne (i j : L) (hij : i < j) : f i ≠ f j := by
    intro heq
    have hstep : (i.val : ℝ) + 1 ≤ j.val := by
      exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    have hgap : c i + 3*r ≤ c j := by
      unfold c
      linarith only [mul_le_mul_of_nonneg_right hstep hr.le]
    have htt := htmin i _ (ht j) (by rw [he]; linarith only [hgap,hr])
    have hdec := hw (f i) (ht i) (ht j) htt
    rw [heq] at hdec
    have hlow := (abs_le.mp (hmatch i)).1
    rw [heq] at hlow
    linarith only [hr,hgap,hdec,hlow,(abs_le.mp (hmatch j)).2]
  have hinj : Function.Injective f := by
    intro i j heq
    rcases lt_trichotomy i j with hl|heq'|hl
    · exact (hne _ _ hl heq).elim
    · exact heq'
    · exact (hne _ _ hl heq.symm).elim
  have hcard := Fintype.card_le_of_injective f hinj
  simp [L] at hcard

end Mettapedia.Analysis.PositivePowerSums
