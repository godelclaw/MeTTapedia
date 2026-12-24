import Mettapedia.QuantumTheory.YangMills.CenteredStarMotion

/-!
# Approximate alignment of opposite arrows

The common drift is divided by the half-side k. On each pair
the difference of the drift and the pair sum is close to
both axes. A pair with well separated arrows has a small
product of the two residual lengths. In a nearly equal pair
a signed projection recovers the length of the common drift
to second order. The latter assertion uses the other pairs
to exclude a vanishing residual along coincident axes.
-/

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace
open Finset

namespace Mettapedia.QuantumTheory.YangMills.CenteredStar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At scale k the two axial coefficients are (r-b)/k, hence at least -3. -/
structure Pair (m x y : E) (a b ε : ℝ) : Prop where
  left : ‖x‖ = 1
  right : ‖y‖ = 1
  lower : -3 ≤ a
  eps : 0 ≤ ε
  small : ε ≤ 1 / 10000
  fst : ‖m - (x+y) - a • x‖ ≤ ε
  snd : ‖m - (x+y) - b • y‖ ≤ ε

namespace Pair

variable {m x y : E} {a b ε : ℝ} (p : Pair m x y a b ε)

include p

theorem lengths : ‖x+y‖^2 + ‖x-y‖^2 = 4 := by
  rw [norm_add_sq_real, norm_sub_sq_real, p.left, p.right]
  ring

theorem length_le : ‖x+y‖ ≤ 2 := by
  simpa only [p.left, p.right, one_add_one_eq_two] using norm_add_le x y

theorem projection : ⟪x,x+y⟫ = ‖x+y‖^2/2 := by
  rw [inner_add_right, real_inner_self_eq_norm_sq, norm_add_sq_real, p.left, p.right]
  ring

theorem alternative : |a| * ‖x+y‖ ≤ 4*ε ∨ |a| * ‖x-y‖ ≤ 4*ε := by
  have hh : ‖a • x - b • y‖ ≤ 2*ε := by
    rw [show a • x - b • y = (m-(x+y)-b • y) - (m-(x+y)-a • x) by abel]
    exact (norm_sub_le _ _).trans (by linarith only [p.fst, p.snd])
  have hd := (abs_norm_sub_norm_le (a • x) (b • y)).trans hh
  rw [norm_smul, norm_smul, p.left, p.right, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs] at hd
  have he : |b + a| ≤ 2*ε ∨ |b - a| ≤ 2*ε := by
    rcases abs_cases a with ha|ha <;> rcases abs_cases b with hb|hb <;>
      rw [ha.1, hb.1] at hd
    · exact .inr (by rwa [abs_sub_comm])
    · exact .inl (by rw [show b + a = a - -b by ring]; exact hd)
    · exact .inl (by rw [show b + a = -(-a - b) by ring, abs_neg]; exact hd)
    · exact .inr (by rw [show b - a = -a - -b by ring]; exact hd)
  rcases he with he|he
  · left
    rw [← Real.norm_eq_abs, ← norm_smul, smul_add,
      show a • x + a • y = a • x - b • y + (b+a) • y by rw [add_smul]; abel]
    apply (norm_add_le _ _).trans
    rw [norm_smul, p.right, mul_one, Real.norm_eq_abs]
    linarith only [hh, he]
  · right
    rw [← Real.norm_eq_abs, ← norm_smul, smul_sub,
      show a • x - a • y = a • x - b • y + (b-a) • y by rw [sub_smul]; abel]
    apply (norm_add_le _ _).trans
    rw [norm_smul, p.right, mul_one, Real.norm_eq_abs]
    linarith only [hh, he]

theorem residual : ‖m-(x+y)‖ ≤ |a| + ε := by
  have hh := norm_le_norm_sub_add (m-(x+y)) (a • x)
  rw [norm_smul, p.left, mul_one, Real.norm_eq_abs] at hh
  linarith only [hh,p.fst]

theorem transverse (hv : 1/8 ≤ ‖x-y‖) :
    ‖m-(x+y)‖*‖x+y‖ ≤ 66*ε ∧
    |⟪m,x+y⟫ - ‖x+y‖^2| ≤ 33*ε*‖x+y‖ := by
  have ha : |a| * ‖x+y‖ ≤ 64*ε := by
    rcases p.alternative with h|h
    · linarith only [p.eps, h]
    · have h' : |a| ≤ 32*ε := by
        linarith only [h, mul_le_mul_of_nonneg_left hv (abs_nonneg a)]
      exact (mul_le_mul_of_nonneg_left p.length_le (abs_nonneg a)).trans (by linarith only [h'])
  refine ⟨(mul_le_mul_of_nonneg_right p.residual (norm_nonneg _)).trans ?_, ?_⟩
  · linarith only [ha, mul_le_mul_of_nonneg_left p.length_le p.eps]
  · have hh := (abs_real_inner_le_norm (m-(x+y)-a • x) (x+y)).trans
      (mul_le_mul_of_nonneg_right p.fst (norm_nonneg _))
    rw [inner_sub_left, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left,
      p.projection] at hh
    have hh' : |a * (‖x+y‖^2/2)| ≤ 32*ε*‖x+y‖ := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖x+y‖^2/2)]
      linarith only [mul_le_mul_of_nonneg_right ha (norm_nonneg (x+y))]
    rw [abs_le] at hh hh' ⊢
    constructor <;> linarith only [hh, hh']

theorem aligned (hv : ‖x-y‖ ≤ 1/8) :
    |a| *‖x-y‖ ≤ 4*ε ∧ ‖m-(2+a) • x‖ ≤ ε+‖x-y‖ := by
  have hz : ‖x-y‖ ≤ ‖x+y‖ := by nlinarith [p.lengths, norm_nonneg (x+y)]
  constructor
  · exact p.alternative.elim (fun h => (mul_le_mul_of_nonneg_left hz (abs_nonneg a)).trans h) id
  · rw [show m-(2+a) • x = m-(x+y)-a • x - (x-y) by rw [add_smul, two_smul]; abel]
    exact (norm_sub_le _ _).trans (add_le_add_left p.fst _)

theorem large_drift (ht : 3/2 ≤ ‖m‖) : -(1/100 : ℝ) ≤ ⟪m,x+y⟫ := by
  rcases le_total (1/8) ‖x-y‖ with hv|hv
  · have hh := (abs_le.mp (p.transverse hv).2).1
    linarith only [hh, sq_nonneg ‖x+y‖, p.small, mul_le_mul_of_nonneg_left p.length_le p.eps]
  · have hh := (p.aligned hv).2
    have hl := norm_le_norm_sub_add m ((2+a) • x)
    rw [norm_smul,p.left,mul_one,Real.norm_eq_abs] at hl
    have hp : 1 ≤ 2+a := by
      rcases abs_cases (2+a) with he|he <;> linarith only [p.small,p.lower,ht,hl,hh,hv,he]
    have hi := (abs_real_inner_le_norm (m-(2+a) • x) (x+y)).trans
      (mul_le_mul hh p.length_le (norm_nonneg _) (by linarith only [p.eps, norm_nonneg (x-y)]))
    rw [inner_sub_left, real_inner_smul_left, p.projection, abs_le] at hi
    have hz : 3 ≤ ‖x+y‖^2 := by nlinarith [p.lengths, norm_nonneg (x-y)]
    linarith only [hi, hv, p.small, mul_le_mul_of_nonneg_right hp (sq_nonneg ‖x+y‖), hz]

theorem near_zero (hv : ‖x-y‖ ≤ 1/8) (ha : |a| ≤ 1/4) :
    3/2 ≤ ‖m‖ ∧ ‖m‖ ≤ 5/2 ∧ 3 ≤ ⟪m,x+y⟫ := by
  have hh : ‖m-(x+y)‖ ≤ 1/4 + 1/10000 := p.residual.trans (add_le_add ha p.small)
  have hz : 15/8 ≤ ‖x+y‖ := by nlinarith [p.lengths, norm_nonneg (x-y), norm_nonneg (x+y)]
  have he := abs_le.mp ((abs_norm_sub_norm_le m (x+y)).trans hh)
  have hl := (real_inner_le_norm (x+y-m) (x+y)).trans (mul_le_mul
    (by rw [norm_sub_rev]; exact hh : ‖x+y-m‖ ≤ 1/4+1/10000) p.length_le
    (norm_nonneg _) (by norm_num))
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at hl
  refine ⟨by linarith only [he,hz], by linarith only [he,p.length_le], ?_⟩
  nlinarith only [hl,hz]

private lemma polar_error {d : ℝ} (hd : ‖m-d • x‖ ≤ 17*ε) :
    ‖m‖ * (‖m‖ - |⟪m,x⟫|) ≤ 289*ε^2 := by
  have hs := pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, p.left, mul_one, sq_abs,
    real_inner_smul_right] at hs
  have hp := abs_real_inner_le_norm m x
  rw [p.left, mul_one] at hp
  linarith only [hs, sq_nonneg (d-⟪m,x⟫), sq_abs ⟪m,x⟫,
    mul_le_mul_of_nonneg_right hp (abs_nonneg ⟪m,x⟫)]

theorem parallel (hv : ‖x-y‖ ≤ 1/8) (ha : 1/4 ≤ |a|) :
    |4-‖x+y‖^2| ≤ 256*ε^2 ∧
    ∃ σ : ℤ, |σ| = 1 ∧ ‖m‖ * |⟪m,x+y⟫ - 2*σ*‖m‖| ≤ 3000*ε^2 := by
  obtain ⟨had,he⟩ := p.aligned hv
  have hd : ‖x-y‖ ≤ 16*ε := by
    linarith only [had, mul_le_mul_of_nonneg_right ha (norm_nonneg (x-y))]
  have hl : ‖m-(2+a) • x‖ ≤ 17*ε := by linarith only [hd, he]
  have hp : |2+a| * ‖x-y‖ ≤ 36*ε := by
    have h := abs_add_le (2:ℝ) a
    norm_num at h
    linarith only [had, hd, mul_le_mul_of_nonneg_right h (norm_nonneg (x-y))]
  have hm : ‖m‖ * ‖x-y‖ ≤ 52*ε := by
    have hh := norm_le_norm_sub_add m ((2+a) • x)
    rw [norm_smul,p.left,mul_one,Real.norm_eq_abs] at hh
    have h' : ‖m‖ ≤ 1 + |2+a| := by linarith only [p.small, hl, hh]
    linarith only [mul_le_mul_of_nonneg_right h' (norm_nonneg (x-y)), hd, hp]
  have hi := (abs_real_inner_le_norm (m-(2+a) • x) (x-y)).trans
    (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  have hj : ⟪x,x-y⟫ = ‖x-y‖^2/2 := by
    rw [inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real,p.left,p.right]; ring
  rw [inner_sub_left, real_inner_smul_left, hj, inner_sub_right] at hi
  have hz : |(2+a) * (‖x-y‖^2/2)| ≤ 18*ε*‖x-y‖ := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖x-y‖^2/2)]
    linarith only [mul_le_mul_of_nonneg_right hp (norm_nonneg (x-y))]
  have hi' : |⟪m,x⟫ - ⟪m,y⟫| ≤ 35*ε*‖x-y‖ := by
    rw [abs_le] at hi hz ⊢
    constructor <;> linarith only [hi, hz]
  have hdiff : ‖m‖ * |⟪m,x⟫ - ⟪m,y⟫| ≤ 1820*ε^2 := by
    linarith only [mul_le_mul_of_nonneg_left hi' (norm_nonneg m), mul_le_mul_of_nonneg_right hm p.eps]
  refine ⟨?_, ?_⟩
  · rw [show 4-‖x+y‖^2 = ‖x-y‖^2 by linarith only [p.lengths], abs_of_nonneg (sq_nonneg _)]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hd 2]
  · have hi₀ := abs_real_inner_le_norm m x
    rw [p.left,mul_one] at hi₀
    rw [← abs_of_nonneg (norm_nonneg m), ← abs_mul, abs_le] at hdiff
    have hf := p.polar_error hl
    rw [inner_add_right]
    rcases abs_cases ⟪m,x⟫ with h|h
    · refine ⟨1,by decide,?_⟩
      rw [h.1] at hf hi₀
      rw [← abs_of_nonneg (norm_nonneg m), ← abs_mul, abs_le, abs_of_nonneg (norm_nonneg m)]
      push_cast
      constructor <;> linarith only [hdiff, hf, sq_nonneg ε, mul_le_mul_of_nonneg_left hi₀ (norm_nonneg m)]
    · refine ⟨-1,by decide,?_⟩
      rw [h.1] at hf hi₀
      rw [← abs_of_nonneg (norm_nonneg m), ← abs_mul, abs_le, abs_of_nonneg (norm_nonneg m)]
      push_cast
      constructor <;> linarith only [hdiff, hf, sq_nonneg ε, mul_le_mul_of_nonneg_left hi₀ (norm_nonneg m)]

end Pair

/-- All indices occur here, so each opposite pair is counted twice. -/
theorem separated_residual {x : Index → E} {a : Index → ℝ} {m : E} {ε C : ℝ}
    (p : ∀ i, Pair m (x i) (x (opp i)) (a i) (a (opp i)) ε)
    (hC : C ≤ 1/3)
    (hs : ∑ i, ⟪m,x i+x (opp i)⟫ = C * ‖m‖^2)
    (i : Index) (hv : ‖x i-x (opp i)‖ ≤ 1/8) : 1/4 ≤ |a i| := by
  by_contra! h
  obtain ⟨hl,hu,hd⟩ := (p i).near_zero hv h.le
  let d (j : Index) := ⟪m,x j+x (opp j)⟫
  have hh : 3 ≤ ∑ j, (d j + 1/100) := by
    refine le_trans (b := d i + 1/100) ?_ (single_le_sum
      (f := fun j => d j + 1/100) (fun j _ => ?_) (mem_univ i))
    · dsimp [d]; linarith only [hd]
    · dsimp [d]; linarith only [(p j).large_drift hl]
  simp only [d,sum_add_distrib,hs,sum_const,card_univ,Index,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at hh
  linarith only [hh, mul_le_mul_of_nonneg_right hC (sq_nonneg ‖m‖),
    pow_le_pow_left₀ (norm_nonneg m) hu 2]

/-- At tolerance u³/10000 the squared lengths and drift projections
are tested in three overlapping ranges. The integer σ is zero on
a separated pair. Otherwise its sign records the orientation. -/
structure PairData (u t d w : ℝ) (σ : ℤ) (i : ℕ) : Prop where
  sign : |σ| ≤ 1
  bit : i ≤ 1
  small : t ≤ u^2 → |w - 4*(|(σ:ℝ)|)| ≤ 4*u^4
  middle : u^2 ≤ t → t ≤ u →
    |w - 4*(|(σ:ℝ)|)| ≤ 4*t^2 ∧ |d-w+4*(|(σ:ℝ)|)-2*σ*t| ≤ u^4
  large : u ≤ t →
    |d-2*σ*t-i*t^2| ≤ t*u^2 ∧ |w-4*(|(σ:ℝ)|)-2*d+4*σ*t+i*t^2| ≤ u^4

namespace Pair

variable {m x y : E} {a b u : ℝ}
  (p : Pair m x y a b (u^3/10000)) (hu : 0 < u) (hu' : u ≤ 1/100)

include p hu hu'

private theorem parallel_data (hv : ‖x-y‖ ≤ 1/8) (ha : 1/4 ≤ |a|) :
    ∃ σ i, PairData u ‖m‖ ⟪m,x+y⟫ (‖x+y‖^2) σ i := by
  obtain ⟨hw, σ, hs, hd⟩ := p.parallel hv ha
  have hσ : |(σ:ℝ)| = 1 := by exact_mod_cast hs
  have hul : u^2 ≤ u := by nlinarith
  have h6 : u^6 ≤ u^4 := by
    linarith only [mul_le_mul_of_nonneg_right (show u^2 ≤ 1 by linarith)
      (by positivity : 0 ≤ u^4)]
  have he : |‖x+y‖^2 - 4| ≤ u^4/4 := by
    rw [abs_sub_comm]; linarith only [hw, h6, show 0 ≤ u^4 by positivity]
  have hi (ht : u^2 ≤ ‖m‖) : |⟪m,x+y⟫ - 2*σ*‖m‖| ≤ u^4/4 := by
    apply le_of_mul_le_mul_left _ (pow_pos hu 2)
    have h := mul_le_mul_of_nonneg_right ht (abs_nonneg (⟪m,x+y⟫ - 2*σ*‖m‖))
    linarith only [hd,h, show 0 ≤ u^6 by positivity]
  refine ⟨σ,0,hs.le,by decide,?_,?_,?_⟩
  · intro
    rw [hσ,mul_one]; linarith only [he, show 0 ≤ u^4 by positivity]
  · intro ht _
    rw [hσ,mul_one]
    have hr := hi (ht := ht)
    constructor
    · linarith only [he, pow_le_pow_left₀ (sq_nonneg u) ht 2, sq_nonneg ‖m‖]
    · rw [abs_le] at he hr ⊢
      constructor <;> linarith only [he, hr, show 0 ≤ u^4 by positivity]
  · intro ht
    rw [hσ,mul_one,Nat.cast_zero,zero_mul,sub_zero,add_zero]
    have hr := hi (ht := hul.trans ht)
    constructor
    · linarith only [hr, mul_le_mul_of_nonneg_right (hul.trans ht) (sq_nonneg u), show 0 ≤ u^4 by positivity]
    · rw [abs_le] at he hr ⊢
      constructor <;> linarith only [he, hr, show 0 ≤ u^4 by positivity]

private theorem transverse_data (hv : 1/8 ≤ ‖x-y‖) :
    ∃ σ i, PairData u ‖m‖ ⟪m,x+y⟫ (‖x+y‖^2) σ i := by
  obtain ⟨hh, hd⟩ := p.transverse hv
  have hul : u^2 ≤ u := by nlinarith
  have hu3 : u^3 ≤ u^2 := by
    linarith only [mul_le_mul_of_nonneg_right (show u ≤ 1 by linarith) (sq_nonneg u)]
  have he : ‖x+y‖ ≤ ‖m‖ + u^2 := by
    rcases (norm_nonneg (x+y)).eq_or_lt with h|h
    · rw [← h]; positivity
    apply le_of_mul_le_mul_right _ h
    linarith only [(abs_le.mp hd).1,real_inner_le_norm m (x+y),
      mul_le_mul_of_nonneg_right hu3 h.le, mul_nonneg (sq_nonneg u) h.le]
  have hw : ‖m‖ ≤ u^2 → |‖x+y‖^2| ≤ 4*u^4 := by
    intro ht
    rw [abs_of_nonneg (sq_nonneg _)]
    linarith only [pow_le_pow_left₀ (norm_nonneg (x+y))
      (show ‖x+y‖ ≤ 2*u^2 by linarith only [he,ht]) 2]
  have hm : u^2 ≤ ‖m‖ → ‖m‖ ≤ u →
      |‖x+y‖^2| ≤ 4*‖m‖^2 ∧ |⟪m,x+y⟫ - ‖x+y‖^2| ≤ u^4 := by
    intro ht ht'
    rw [abs_of_nonneg (sq_nonneg _)]
    have hz : ‖x+y‖ ≤ 2*‖m‖ := by linarith only [he, ht]
    constructor
    · linarith only [pow_le_pow_left₀ (norm_nonneg _) hz 2]
    · linarith only [hd, mul_le_mul_of_nonneg_left (hz.trans (by linarith only [ht'] : 2*‖m‖ ≤ 2*u))
        (pow_pos hu 3).le, show 0 ≤ u^4 by positivity]
  rcases le_total ‖x+y‖ ‖m-(x+y)‖ with hr|hr
  · refine ⟨0,0,by decide,by decide,by simpa using hw,by simpa using hm,?_⟩
    intro ht
    have hz : ‖x+y‖ ≤ u^2/4 := by
      apply le_of_mul_le_mul_left _ hu
      have hh' : u ≤ ‖m-(x+y)‖*2 := by
        linarith only [ht,hr,norm_le_norm_sub_add m (x+y)]
      linarith only [mul_le_mul_of_nonneg_right hh' (norm_nonneg (x+y)),hh,pow_pos hu 3]
    have hi := (abs_real_inner_le_norm m (x+y)).trans
      (mul_le_mul_of_nonneg_left (show ‖x+y‖ ≤ u^2 by linarith only [hz,sq_nonneg u])
        (norm_nonneg m))
    simp only [Int.cast_zero,abs_zero,Nat.cast_zero,mul_zero,zero_mul,sub_zero,add_zero]
    refine ⟨hi,?_⟩
    have hw' := pow_le_pow_left₀ (norm_nonneg _) hz 2
    have hd' : |⟪m,x+y⟫ - ‖x+y‖^2| ≤ u^4/4 := by
      linarith only [hd,mul_le_mul_of_nonneg_left (show ‖x+y‖ ≤ u by
        linarith only [hz,hul,hu]) (pow_pos hu 3).le, pow_pos hu 4]
    rw [abs_le] at hd' ⊢
    constructor <;> linarith only [hd',hw',sq_nonneg ‖x+y‖,pow_pos hu 4]
  · refine ⟨0,1,by decide,by decide,by simpa using hw,by simpa using hm,?_⟩
    intro ht
    have hz : ‖m-(x+y)‖ ≤ u^2 := by
      apply le_of_mul_le_mul_left _ hu
      have hh' : u ≤ ‖x+y‖*2 := by
        linarith only [ht,hr,norm_le_norm_sub_add m (x+y)]
      linarith only [mul_le_mul_of_nonneg_right hh' (norm_nonneg (m-(x+y))),hh,pow_pos hu 3]
    have hi := (abs_real_inner_le_norm m (m-(x+y))).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg m))
    rw [inner_sub_right, real_inner_self_eq_norm_sq, abs_sub_comm] at hi
    simp only [Int.cast_zero,abs_zero,Nat.cast_one,mul_zero,zero_mul,sub_zero,add_zero,one_mul]
    refine ⟨hi,?_⟩
    rw [show ‖x+y‖^2 - 2*⟪m,x+y⟫ + ‖m‖^2 = ‖m-(x+y)‖^2 by rw [norm_sub_sq_real]; ring,
      abs_of_nonneg (sq_nonneg _)]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hz 2]

theorem data (h : ‖x-y‖ ≤ 1/8 → 1/4 ≤ |a|) :
    ∃ σ i, PairData u ‖m‖ ⟪m,x+y⟫ (‖x+y‖^2) σ i := by
  rcases le_total ‖x-y‖ (1/8) with hv|hv
  · exact p.parallel_data hu hu' hv (h hv)
  · exact p.transverse_data hu hu' hv

end Pair
end Mettapedia.QuantumTheory.YangMills.CenteredStar
