import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A momentum response from separated odd measurements

An odd real slab has skew-adjoint transfer matrix. Its autocorrelations on a
time circle at disjoint placements have a common negative contribution from
the energy diagonal. Bound this diagonal using the second moment of a sum
of substitute measurements, allowing error at every separated pair.
A second method uses an even transverse cut and bounds on spatial
differences of the two-copy function away from a bounded set.
The value assigned at coincidence cancels.
-/

open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

namespace Mettapedia.Analysis.ThermalTilt

variable {ι α : Type*}

/-- The diagonal bound follows from positivity on the vector of all ones.
The comparison away from the diagonal needs only one inequality. -/
theorem separated (s : Finset ι) (G : ι → ι → ℝ)
    (hs : 1 < (s.card : ℝ)) (hG : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, G a b)
    {K δ J : ℝ} (hd : ∀ a ∈ s, G a a ≤ K)
    (hoff : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → G a b ≤ δ - J) :
    J ≤ K / (s.card - 1 : ℝ) + δ := by
  classical
  have hrow (a) (ha : a ∈ s) :
      ∑ b ∈ s, G a b ≤ K + (s.card - 1 : ℝ) * (δ - J) := by
    calc
      _ ≤ ∑ b ∈ s, ((if a = b then K - (δ - J) else 0) + (δ - J)) := by
        refine Finset.sum_le_sum fun b hb => ?_
        by_cases e : a = b
        · subst b
          simpa using hd a ha
        · simpa [e] using hoff a ha b hb e
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq_of_mem s a (fun _ => K - (δ - J)) ha,
          Finset.sum_const, nsmul_eq_mul]
        ring
  have h := hG.trans (Finset.sum_le_sum hrow)
  rw [Finset.sum_const, nsmul_eq_mul] at h
  have hh := nonneg_of_mul_nonneg_right h (by linarith : 0 < (s.card : ℝ))
  rw [← sub_le_iff_le_add, le_div_iff₀ (sub_pos.mpr hs)]
  linarith

/-- Summand of the real two-slab trace, with arbitrary positive gap weights. -/
def term (X : α → α → ℂ) (w : α → α → ℝ) (p : α × α) : ℝ :=
  w p.1 p.2 * (X p.1 p.2 * X p.2 p.1).re

theorem term_eq (X : α → α → ℂ) (hX : ∀ i j, X j i = -conj (X i j))
    (w : α → α → ℝ) (p : α × α) :
    term X w p = -(w p.1 p.2 * ‖X p.1 p.2‖ ^ 2) := by
  simp only [term, hX p.1 p.2, mul_neg, Complex.mul_conj, Complex.neg_re, Complex.ofReal_re,
    Complex.sq_norm]

/-- Every gap gives the same one-sided estimate, including repeated eigenvalues. -/
theorem diagonal (X : α → α → ℂ) (hX : ∀ i j, X j i = -conj (X i j))
    (w : α → α → ℝ) (hw : ∀ i j, 0 ≤ w i j) (ht : Summable (term X w))
    (s : Finset α) :
    ∑' p, term X w p ≤ -(∑ i ∈ s, w i i * ‖X i i‖ ^ 2) := by
  classical
  let diag : α → α × α := fun i => (i,i)
  have hn (p : α × α) : 0 ≤ -term X w p := by
    rw [term_eq X hX, neg_neg]
    exact mul_nonneg (hw _ _) (sq_nonneg _)
  have h := ht.neg.sum_le_tsum (s.image diag) fun p _ => hn p
  rw [tsum_neg, Finset.sum_image (Set.injOn_of_injective
    (show Function.Injective diag from fun _ _ e => congrArg Prod.fst e))] at h
  simpa only [diag, term_eq X hX, neg_neg] using neg_le_neg h

/-- The diagonal estimate may be supplied on all finite spectral subsets. -/
theorem of_diagonal (X : α → α → ℂ) (ρ c p : α → ℝ) (hρ : ∀ i, 0 ≤ ρ i)
    {B : ℝ} (hdiag : ∀ t : Finset α, (∑ i ∈ t, ρ i * c i ^ 2 * ‖X i i‖ ^ 2) ≤ B)
    (hp : Summable fun i => ρ i * p i ^ 2) :
    Summable (fun i => ρ i * p i * c i * (X i i).im) ∧
    (∑' i, ρ i * p i * c i * (X i i).im) ^ 2 ≤ (∑' i, ρ i * p i ^ 2) * B := by
  let f i := Real.sqrt (ρ i) * p i
  let g i := Real.sqrt (ρ i) * (c i * (X i i).im)
  have he (i) : ρ i * p i * c i * (X i i).im = f i * g i := by
    dsimp [f,g]
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hρ i)]
    ring
  have hdg (i) : g i ^ 2 ≤ ρ i * c i ^ 2 * ‖X i i‖ ^ 2 := by
    simp only [g, mul_pow, Real.sq_sqrt (hρ i), ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hρ i) (sq_nonneg _))
    rw [Complex.sq_norm, Complex.normSq_apply, sq]
    exact le_add_of_nonneg_left (mul_self_nonneg _)
  have hg (t : Finset α) : (∑ i ∈ t, g i ^ 2) ≤ B :=
    (Finset.sum_le_sum fun i _ => hdg i).trans (hdiag t)
  have hsg : Summable (fun i => g i ^ 2) := summable_of_sum_le (fun _ => sq_nonneg _) hg
  have hr : Summable (fun i => ρ i * p i * c i * (X i i).im) := by
    refine Summable.of_norm_bounded (hp.add hsg) fun i => ?_
    change ‖ρ i * p i * c i * (X i i).im‖ ≤ ρ i * p i ^ 2 + g i ^ 2
    rw [he, Real.norm_eq_abs, abs_le, show ρ i * p i ^ 2 = f i ^ 2 by
      simp only [f, mul_pow, Real.sq_sqrt (hρ i)]]
    constructor <;> nlinarith [sq_nonneg (f i - g i), sq_nonneg (f i + g i)]
  refine ⟨hr, le_of_tendsto (hr.hasSum.pow 2) (Filter.Eventually.of_forall fun t => ?_)⟩
  change (∑ i ∈ t, ρ i * p i * c i * (X i i).im) ^ 2 ≤ _
  simp_rw [he]
  refine (Finset.sum_mul_sq_le_sq_mul_sq t f g).trans
    (mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (tsum_nonneg fun i => mul_nonneg (hρ i) (sq_nonneg _)))
  · simpa only [f, mul_pow, Real.sq_sqrt (hρ _)] using
      hp.sum_le_tsum t (fun i _ => mul_nonneg (hρ i) (sq_nonneg _))
  · exact hg t

/-- The diagonal response may be tested with any real spectral multiplier.
In a thermal shift it is the axial momentum times the period.
The identity on the diagonal says that the total margin between the
two insertions is independent of their displacement. -/
theorem response (s : Finset ι) (G : ι → ι → ℝ)
    (hs : 1 < (s.card : ℝ)) (hG : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, G a b)
    {K δ : ℝ} (hd : ∀ a ∈ s, G a a ≤ K)
    (X : α → α → ℂ) (hX : ∀ i j, X j i = -conj (X i j))
    (ρ c p : α → ℝ) (hρ : ∀ i, 0 ≤ ρ i)
    (hw : ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      ∃ w : α → α → ℝ, (∀ i j, 0 ≤ w i j) ∧ (∀ i, w i i = ρ i * c i ^ 2) ∧
        Summable (term X w) ∧ G a b ≤ δ + ∑' t, term X w t)
    (hp : Summable fun i => ρ i * p i ^ 2) :
    Summable (fun i => ρ i * p i * c i * (X i i).im) ∧
    (∑' i, ρ i * p i * c i * (X i i).im) ^ 2 ≤
      (∑' i, ρ i * p i ^ 2) * (K / (s.card - 1 : ℝ) + δ) := by
  have hdiag (t : Finset α) : (∑ i ∈ t, ρ i * c i ^ 2 * ‖X i i‖ ^ 2) ≤ K / (s.card - 1 : ℝ) + δ := by
    refine separated s G hs hG hd fun a ha b hb hab => ?_
    obtain ⟨w, hw₀, hw₁, ht, h⟩ := hw a ha b hb hab
    have hh := diagonal X hX w hw₀ ht t
    simp only [hw₁] at hh
    exact h.trans ((add_le_add_right hh _).trans_eq (sub_eq_add_neg _ _).symm)
  exact of_diagonal X ρ c p hρ hdiag hp

/-- If the heat ratio at half the period is at most exp B, momentum
in units of inverse period has second moment at most 8 B² + 32.
The inequality only needs the corresponding exponential moment. -/
theorem half_period {ρ p : α → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (h₁ : HasSum ρ 1) {B : ℝ}
    (hhalf : Summable fun i => ρ i * Real.exp (|p i| / 2))
    (hupper : (∑' i, ρ i * Real.exp (|p i| / 2)) ≤ Real.exp B) :
    Summable (fun i => ρ i * p i ^ 2) ∧ (∑' i, ρ i * p i ^ 2) ≤ 8 * B ^ 2 + 32 := by
  have he (x : ℝ) :
      x ^ 2 ≤ 8 * B ^ 2 + 32 * (Real.exp (|x| / 2) / Real.exp B) := by
    let u := (|x| / 2 - B) / 2
    have hu : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    rw [← Real.exp_sub, show |x| / 2 - B = u + u by dsimp [u]; ring, Real.exp_add]
    have ha : |x| ≤ 2 * B + 4 * Real.exp u := by dsimp [u] at *; linarith
    have h := pow_le_pow_left₀ (abs_nonneg x) ha 2
    rw [sq_abs] at h
    nlinarith [sq_nonneg (2 * B - 4 * Real.exp u)]
  have hs := (h₁.mul_left (8 * B ^ 2)).add
    (hhalf.hasSum.mul_left (32 / Real.exp B))
  have hb (i : α) : ρ i * p i ^ 2 ≤
      8 * B ^ 2 * ρ i + 32 / Real.exp B * (ρ i * Real.exp (|p i| / 2)) := by
    refine (mul_le_mul_of_nonneg_left (he (p i)) (hρ i)).trans_eq ?_
    ring
  have hnn (i : α) : 0 ≤ ρ i * p i ^ 2 := mul_nonneg (hρ i) (sq_nonneg _)
  have hsum : Summable (fun i => ρ i * p i ^ 2) :=
    Summable.of_nonneg_of_le hnn hb hs.summable
  refine ⟨hsum, (hsum.tsum_le_tsum hb hs.summable).trans ?_⟩
  rw [hs.tsum_eq, mul_one]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hupper
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 32) (Real.exp_pos B).le)).trans_eq ?_)
  exact div_mul_cancel₀ _ (Real.exp_pos _).ne'

/-- Coordinates on a finite grid in a chosen transfer direction.
The permutation advances one site in that direction. -/
structure Cut (G ι κ : Type*) where
  grid : (ι × κ) ≃ G
  next : Equiv.Perm ι
  sign : ι → ℝ
  flip : ∀ i, sign (next i) = -sign i
  unit : ∀ i, |sign i| = 1

namespace Cut

variable {G κ : Type*} [Fintype G] [Fintype ι] [Fintype κ] (A : Cut G ι κ)

/-- An even period permits a sign reversal on every unit translation,
including the step across the seam. -/
def periodic {m : ℕ} (hm : 2 ∣ m) (e : (ZMod m × κ) ≃ G) : Cut G (ZMod m) κ where
  grid := e
  next := Equiv.addRight (1 : ZMod m)
  sign i := if ZMod.castHom hm (ZMod 2) i = 0 then 1 else -1
  flip i := by
    change (if ZMod.castHom hm (ZMod 2) (i+1) = 0 then (1:ℝ) else -1) = _
    rw [map_add, map_one]
    have h : ∀ a : ZMod 2, a = 0 ∨ a + 1 = 0 := by decide
    rcases h (ZMod.castHom hm (ZMod 2) i) with h0|h1
    · simp [h0]
    · have h0 : ZMod.castHom hm (ZMod 2) i ≠ 0 := by
        intro h0
        simp [h0] at h1
      simp only [h1, h0, ↓reduceIte, neg_neg]
  unit i := by split <;> simp

def weight (f : G → ℝ) : ℝ := ∑ i, A.sign i * ∑ j, f (A.grid (i,j))

def step (f : G → ℝ) : G → ℝ := fun x =>
  f (A.grid (A.next (A.grid.symm x).1, (A.grid.symm x).2)) - f x

def row (f : G → ℝ) (i : ι) := ∑ j, f (A.grid (i,j))

omit [Fintype G] in
theorem weight_step (f : G → ℝ) : A.weight (A.step f) = -2 * A.weight f := by
  have eq := Equiv.sum_comp A.next (fun i => A.sign i * ∑ j, f (A.grid (i,j)))
  simp only [A.flip, neg_mul, Finset.sum_neg_distrib] at eq
  simp only [weight, step, Equiv.symm_apply_apply, Finset.sum_sub_distrib,
    mul_sub, ← eq]
  ring

theorem weight_bound (f : G → ℝ) (n : ℕ) :
    2^n * |A.weight f| ≤ ∑ x, |(A.step^[n] f) x| := by
  induction n generalizing f with
  | zero =>
    simp only [pow_zero, one_mul, Function.iterate_zero, id_eq]
    rw [← Equiv.sum_comp A.grid (fun x => |f x|), Fintype.sum_prod_type]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul, A.unit, one_mul]
    exact Finset.abs_sum_le_sum_abs _ _
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have h := ih (A.step f)
    rw [weight_step, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2), ← mul_assoc,
        ← pow_succ] at h
    exact h

theorem estimate (f : G → ℝ) {J : ℝ}
    (h : ∀ i, A.sign i ≠ 1 → A.row f i ≤ -(Fintype.card κ : ℝ) * J) :
    (Fintype.card G : ℝ) * J ≤ A.weight f - ∑ x, f x := by
  have h0 : ∑ i, A.sign i = 0 := by
    have hh := Equiv.sum_comp A.next A.sign
    simp only [A.flip, Finset.sum_neg_distrib] at hh
    linarith
  have h1 (i) :
      (1 - A.sign i) * ((Fintype.card κ : ℝ) * J) ≤ A.sign i * A.row f i - A.row f i := by
    by_cases he : A.sign i = 1
    · simp [he]
    have hn := (le_abs_self _).trans (A.unit i).le
    linarith only [mul_le_mul_of_nonneg_left (h i he) (sub_nonneg.mpr hn)]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => h1 i
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, h0, sub_zero, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, Finset.sum_sub_distrib] at hh
  rw [← Equiv.sum_comp A.grid f, Fintype.sum_prod_type, ← Fintype.card_congr A.grid,
      Fintype.card_prod, Nat.cast_mul, mul_assoc]
  exact hh


variable {ι' κ' : Type*} [Fintype ι'] [Fintype κ']

/-- Subtracting the even cut from the odd cut removes the unweighted
sum over the full grid, hence also the unmeasured coincident product.
The periods in the two directions may differ. -/
theorem difference (B : Cut G ι' κ') (f : G → ℝ) {J : ℝ}
    (ho : ∀ i, A.sign i ≠ 1 → A.row f i ≤ -(Fintype.card κ : ℝ) * J)
    (he : ∀ i, B.sign i ≠ 1 → 0 ≤ B.row f i)
    (n : ℕ) :
    2^n * ((Fintype.card G : ℝ) * J) ≤
      (∑ x, |(A.step^[n] f) x|) + ∑ x, |(B.step^[n] f) x| := by
  have hb := B.estimate (fun x => - f x) (J := 0) (by
    intro i hi
    simpa only [row, Finset.sum_neg_distrib, mul_zero, neg_nonpos] using he i hi)
  have heq : B.weight (fun x => -f x) = -B.weight f := by
    simp only [weight, Finset.sum_neg_distrib, mul_neg]
  rw [heq, Finset.sum_neg_distrib, mul_zero] at hb
  refine le_trans ?_ (add_le_add (A.weight_bound f n) (B.weight_bound f n))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by
    linarith only [A.estimate f ho, hb, le_abs_self (A.weight f), neg_le_abs (B.weight f)])
    (by positivity)

/-- The skew slab in each odd row may already have been averaged over the
transverse shifts. Spatial averaging preserves its energy diagonal. -/
theorem response [Nonempty G] (B : Cut G ι' κ') (f : G → ℝ)
    (he : ∀ i, B.sign i ≠ 1 → 0 ≤ B.row f i)
    (X : α → α → ℂ) (ρ c p : α → ℝ) (hρ : ∀ i, 0 ≤ ρ i)
    (ho : ∀ u, A.sign u ≠ 1 → ∃ (Y : α → α → ℂ) (w : α → α → ℝ),
      (∀ i j, Y j i = -conj (Y i j)) ∧ (∀ i, Y i i = X i i) ∧
      (∀ i j, 0 ≤ w i j) ∧ (∀ i, w i i = ρ i * c i ^ 2) ∧ Summable (term Y w) ∧
      A.row f u = (Fintype.card κ : ℝ) * ∑' t, term Y w t)
    (hp : Summable fun i => ρ i * p i ^ 2)
    (n : ℕ) :
    Summable (fun i => ρ i * p i * c i * (X i i).im) ∧
    (∑' i, ρ i * p i * c i * (X i i).im) ^ 2 ≤
      (∑' i, ρ i * p i ^ 2) * (((∑ x, |(A.step^[n] f) x|) + ∑ x, |(B.step^[n] f) x|) /
        (2^n * (Fintype.card G : ℝ))) := by
  apply of_diagonal X ρ c p hρ _ hp
  intro t
  have hcard := Fintype.card_pos (α := G)
  rw [le_div_iff₀ (by positivity), mul_comm, mul_assoc]
  refine A.difference B f (fun u hu => ?_) he n
  obtain ⟨Y,w,hY,hX,hw,hi,hs,hr⟩ := ho u hu
  have hh := diagonal Y hY w hw hs t
  simp only [hi,hX] at hh
  rw [hr, neg_mul, ← mul_neg]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

end Cut

end Mettapedia.Analysis.ThermalTilt
