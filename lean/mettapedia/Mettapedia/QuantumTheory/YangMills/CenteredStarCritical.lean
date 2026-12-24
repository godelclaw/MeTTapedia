import Mettapedia.QuantumTheory.YangMills.CenteredStarPair

/-!
# Energy levels of a perturbed centered star

A uniform power bound, with exponent 4/3, for the distance from
the energy to an explicit finite set. The only hypothesis on the
arrows apart from unit length is a small error in the original
eight alignment equations, with arbitrary nonnegative radii.
The levels may include values which are never attained at alignment.
-/

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace
open Finset

namespace Mettapedia.QuantumTheory.YangMills.CenteredStar

private lemma sum_eight {f : Index → ℝ} {M : ℝ} (h : ∀ i, |f i| ≤ M) :
    |∑ i, f i| ≤ 8*M := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const,card_univ,Index,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
    sum_le_sum (s := univ) (fun i _ => h i)

def levels (C : ℝ) : Finset ℝ :=
  (range 9).biUnion fun p => (Finset.Icc (-8 : ℤ) 8).biUnion fun s =>
    (range 9).image fun j : ℕ => -(4*(p:ℝ)) + 4*(s:ℝ)^2/(C-j)

private lemma base_mem (C : ℝ) {p : ℕ} (hp : p ≤ 8) :
    -(4*(p:ℝ)) ∈ levels C := by
  unfold levels
  exact mem_biUnion.mpr ⟨p,mem_range.mpr (by omega),mem_biUnion.mpr ⟨0,by decide,
    mem_image.mpr ⟨0,by decide,by simp⟩⟩⟩

private lemma discrete_square {C t u e p s : ℝ} {j : ℕ}
    (hC : 0 < C) (hC' : C ≤ 1/3) (hu : 0 < u) (ht : u ≤ t)
    (hd : |C*t^2-2*s*t-j*t^2| ≤ 8*(t*u^2))
    (hw : |e+4*p+(C-j)*t^2-4*s*t| ≤ 8*u^4) :
    C * |e - (-(4*p)+4*s^2/(C-j))| ≤ 100*u^4 := by
  let D := C-j
  have hc : C ≤ |D| := by
    rcases Nat.eq_zero_or_pos j with hj|hj
    · simp [D,hj,abs_of_pos hC]
    have hn : (1:ℝ) ≤ j := by exact_mod_cast hj
    dsimp [D]
    linarith only [hn,hC',neg_le_abs (C-(j:ℝ))]
  have hn : D ≠ 0 := abs_pos.mp (hC.trans_le hc)
  have he : |D*t - 2*s| ≤ 8*u^2 := by
    apply le_of_mul_le_mul_right _ (hu.trans_le ht)
    rw [← abs_of_pos (hu.trans_le ht), ← abs_mul, abs_of_pos (hu.trans_le ht)]
    rw [show (D*t - 2*s)*t = C*t^2-2*s*t-j*t^2 by unfold D; ring, show 8*u^2*t = 8*(t*u^2) by ring]
    exact hd
  have hl : |D| * |e - (-(4*p)+4*s^2/D)| ≤
      |D| * |e+4*p+D*t^2-4*s*t| + (D*t - 2*s)^2 := by
    rw [← abs_mul, ← abs_mul, show D * (e- (-(4*p)+4*s^2/D)) =
      D*(e+4*p+D*t^2-4*s*t) - (D*t-2*s)^2 by field_simp; ring]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg (D*t-2*s))])
  have he' := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at he'
  have hl' : |D| * |e - (-(4*p)+4*s^2/D)| ≤ |D| *(8*u^4)+64*u^4 := by
    linarith only [hl,he',mul_le_mul_of_nonneg_left hw (abs_nonneg D)]
  have he'' := mul_le_mul_of_nonneg_left hl' hC.le
  apply le_of_mul_le_mul_left _ (hC.trans_le hc)
  linarith only [he'', mul_le_mul_of_nonneg_right hc (pow_pos hu 4).le,
    mul_le_mul_of_nonneg_right hC' (mul_nonneg (abs_nonneg D) (pow_pos hu 4).le),
    mul_nonneg (abs_nonneg D) (pow_pos hu 4).le]

theorem PairData.near_level {C u t : ℝ} {d w : Index → ℝ} {σ : Index → ℤ}
    {i : Index → ℕ} (hC : 0 < C) (hC' : C ≤ 1/3) (hu : 0 < u)
    (hu' : u ≤ 1/100) (ht : 0 ≤ t)
    (hs : ∑ l, d l = C*t^2) (h : ∀ l, PairData u t (d l) (w l) (σ l) (i l)) :
    ∃ a ∈ levels C, C * |(C*t^2 - ∑ l, w l)-a| ≤ 100*u^4 := by
  let p := ∑ l, (σ l).natAbs
  let s := ∑ l, σ l
  let j := ∑ l, i l
  have hp : p ≤ 8 := by
    have hl := sum_le_sum (s := univ) (f := fun l => (σ l).natAbs) (g := fun _ => 1)
      (fun l _ => by have := abs_le.mp (h l).sign; omega)
    simpa [Index,p] using hl
  have hp' : ∑ l, |(σ l:ℝ)| = (p:ℝ) := by simp [p]
  have hs' : ∑ l, (σ l : ℝ) = (s:ℝ) := by simp [s]
  have hj' : ∑ l, (i l : ℝ) = (j:ℝ) := by simp [j]
  have low {x : ℝ} (hx : t ≤ x) (hb : |(∑ l, w l) - 4*p| ≤ 32*x^2) :
      |C*t^2 - ∑ l, w l - -(4*(p:ℝ))| ≤ 33*x^2 := by
    rw [abs_le] at hb ⊢
    constructor <;> linarith only [hb,mul_nonneg hC.le (sq_nonneg t),
      pow_le_pow_left₀ ht hx 2,mul_le_mul_of_nonneg_right hC' (sq_nonneg t),sq_nonneg x]
  rcases le_total t (u^2) with ht₀|ht₀
  · have hh := sum_eight (fun l => (h l).small ht₀)
    rw [sum_sub_distrib,←mul_sum,hp'] at hh
    have hb := low ht₀ (by linarith only [hh])
    refine ⟨_,base_mem C hp,?_⟩
    linarith only [hb, mul_le_mul_of_nonneg_right hC' (abs_nonneg
      (C*t^2 - ∑ l, w l - -(4*(p:ℝ)))),pow_pos hu 4]
  rcases le_total t u with ht₁|ht₁
  · have hw := sum_eight (fun l => ((h l).middle ht₀ ht₁).1)
    rw [sum_sub_distrib,←mul_sum,hp'] at hw
    have hb := low (le_refl t) (by linarith only [hw])
    have hd := sum_eight (fun l => ((h l).middle ht₀ ht₁).2)
    rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,hs,←mul_sum,hp',←sum_mul,←mul_sum,hs'] at hd
    have hz : s = 0 := by
      by_contra hn
      have hh : (1:ℝ) ≤ |(s:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |s| from Int.add_one_le_of_lt (abs_pos.mpr hn))
      have hh' : |2*(s:ℝ)*t| ≤ 41*t^2 := by
        rw [abs_le] at hb hd ⊢
        constructor <;> linarith only [hb,hd,pow_le_pow_left₀ (sq_nonneg u) ht₀ 2]
      rw [abs_mul,abs_mul,abs_of_nonneg ht,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh'
      linarith only [hh',mul_le_mul_of_nonneg_right hh ht, (pow_pos hu 2).trans_le ht₀,
        mul_le_mul_of_nonneg_left (ht₁.trans hu') ht]
    rw [hz, Int.cast_zero,mul_zero,zero_mul,sub_zero] at hd
    refine ⟨_,base_mem C hp,?_⟩
    rw [sub_neg_eq_add]
    linarith only [hd, mul_le_mul_of_nonneg_right hC' (abs_nonneg
      (C*t^2 - ∑ l, w l + 4*(p:ℝ))),pow_pos hu 4]
  · have hw := sum_eight (fun l => ((h l).large ht₁).2)
    have hd := sum_eight (fun l => ((h l).large ht₁).1)
    simp only [sum_sub_distrib,sum_add_distrib,←sum_mul,←mul_sum,hp',hs',hj',hs] at hw hd
    have hj : j ≤ 8 := by
      simpa [Index,j] using sum_le_sum (s := univ) (fun l _ => (h l).bit)
    have hσ : |s| ≤ 8 := by
      exact (abs_sum_le_sum_abs _ _).trans (by
        simpa [Index] using sum_le_sum (s := univ) (fun l _ => (h l).sign))
    refine ⟨_,mem_biUnion.mpr ⟨p,mem_range.mpr (by omega),mem_biUnion.mpr
      ⟨s,mem_Icc.mpr (abs_le.mp hσ),mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩⟩⟩,
      discrete_square hC hC' hu ht₁ hd ?_⟩
    rw [abs_le] at hw ⊢
    constructor <;> linarith only [hw]

def ratio (k : ℕ) : ℝ := 2*k/common k

theorem ratio_bounds {k : ℕ} (hk : 1 ≤ k) :
    0 < common k ∧ 0 < ratio k ∧ ratio k ≤ 1/3 := by
  have ht : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hm := common_bound hk
  unfold side at hm
  have hs : 6*(k:ℝ) < common k := by nlinarith
  have hc : 0 < common k := by linarith
  unfold ratio
  refine ⟨hc, div_pos (by linarith) hc, (div_le_iff₀ hc).mpr ?_⟩
  linarith

def critical (k : ℕ) : Finset ℝ :=
  (levels (ratio k)).image fun a => 8*side k + (k:ℝ)/2*a

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma normalized_drift {k : ℕ} (hk : 1 ≤ k) (x : Index → E)
    {m : E} (hm : drift k x = (k:ℝ) • m) :
    ∑ i, ⟪m,x i+x (opp i)⟫ = ratio k * ‖m‖^2 := by
  have hc := (ratio_bounds hk).1
  have hh := congrArg (fun v => ⟪m,v⟫) hm
  simp only [drift,real_inner_smul_right,real_inner_self_eq_norm_sq] at hh
  rw [← inner_sum,sum_add_distrib,Equiv.sum_comp opp x,inner_add_right,ratio]
  field_simp
  linarith only [hh]

theorem normalized_energy {k : ℕ} {x : Index → E} (hk : 1 ≤ k) (hx : ∀ i, ‖x i‖ = 1)
    {m : E} (hm : drift k x = (k:ℝ) • m) :
    energy k x = 8*side k + (k:ℝ)/2 *
      (ratio k * ‖m‖^2 - ∑ i, ‖x i+x (opp i)‖^2) := by
  have hr (i : Index) :
      ⟪x i,row k x i⟫ = side k + k*⟪m,x i⟫ - (k:ℝ)/2 * ‖x i+x (opp i)‖^2 := by
    rw [row,hm,inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,norm_add_sq_real,hx,hx,side,
      real_inner_comm (x i) m]
    ring
  have hh := normalized_drift hk x hm
  rw [← inner_sum,sum_add_distrib,Equiv.sum_comp opp x,inner_add_right] at hh
  simp only [energy,form,hr,sum_sub_distrib,sum_add_distrib,←mul_sum,sum_const,card_univ,
    Index,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,←inner_sum]
  linarith only [congrArg (fun z => (k:ℝ) * z) hh]

/-- At unnormalized row error k u³/10000 the distance to the finite
list of energy levels is bounded by 25 c u⁴, including at a zero row. -/
theorem critical_bound {k : ℕ} {x : Index → E} {r : Index → ℝ} {u : ℝ}
    (hk : 1 ≤ k) (hu : 0 < u) (hu' : u ≤ 1/100)
    (hx : ∀ i, ‖x i‖ = 1) (hr : ∀ i, 0 ≤ r i)
    (he : ∀ i, ‖row k x i - r i • x i‖ ≤ k * (u^3/10000)) :
    ∃ a ∈ critical k, |energy k x - a| ≤ 25*common k*u^4 := by
  have ht : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  let m := (k:ℝ)⁻¹ • drift k x
  let f (i : Index) := (r i-side k)/k
  have hm : drift k x = (k:ℝ) • m := by simp [m,smul_smul,hp.ne']
  have hf (i : Index) : ‖m-(x i+x (opp i))-f i • x i‖ ≤ u^3/10000 := by
    apply le_of_mul_le_mul_left _ hp
    have hh : (k:ℝ) * f i = r i - side k := mul_div_cancel₀ _ hp.ne'
    rw [← Real.norm_of_nonneg hp.le,← norm_smul,Real.norm_of_nonneg hp.le,
      smul_sub,smul_sub,← hm,smul_smul,hh]
    have hg : drift k x - (k:ℝ) • (x i + x (opp i)) - (r i-side k) • x i =
        row k x i - r i • x i := by rw [row,side,sub_smul]; module
    rw [hg]
    exact he i
  have p (i : Index) : Pair m (x i) (x (opp i)) (f i) (f (opp i)) (u^3/10000) := by
    refine ⟨hx _,hx _,(le_div_iff₀ hp).mpr ?_,by positivity,?_,hf i,?_⟩
    · unfold side; linarith only [hr i,ht]
    · linarith only [pow_le_pow_left₀ hu.le hu' 3]
    · simpa only [opp_opp,add_comm (x (opp i))] using hf (opp i)
  obtain ⟨hc,hC,hC'⟩ := ratio_bounds hk
  have hs := normalized_drift hk x hm
  choose σ j hj using fun i => (p i).data hu hu' (separated_residual p hC' hs i)
  obtain ⟨a,ha,ha'⟩ := PairData.near_level hC hC' hu hu' (norm_nonneg m) hs hj
  refine ⟨_,mem_image_of_mem _ ha,?_⟩
  rw [normalized_energy hk hx hm,add_sub_add_left_eq_sub,←mul_sub,abs_mul,
    abs_of_pos (by positivity : 0 < (k:ℝ)/2)]
  unfold ratio at ha' ⊢
  rw [div_mul_eq_mul_div, div_le_iff₀ hc] at ha'
  linarith only [ha']

end Mettapedia.QuantumTheory.YangMills.CenteredStar
