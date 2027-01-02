import Mettapedia.QuantumTheory.YangMills.CenteredStarMotion
import Mettapedia.QuantumTheory.YangMills.CenteredStarRadii

/-!
# Expansion of volume around an aligned star

Use the classification of the radii and test four constrained Rayleigh
quotients at once. The probes in colour space are orthogonal although
the corresponding variations of the eight arrows can be dependent.
A zero variation is harmless because each expansion is clipped below
at one. The bound applies to the expanding determinant, including when
the fourth direction becomes neutral.
-/

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace
open Finset

namespace Mettapedia.QuantumTheory.YangMills.CenteredStar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Start with the most constrained probe. The missing constraints
at each subsequent stage pay for orthogonality to the previous probes. -/
theorem orthogonal_probes [FiniteDimensional ℝ E] {d : ℕ} (hd : Module.finrank ℝ E = d)
    {n : ℕ} (hn : n ≤ d) (f : ∀ i : Fin n, E →ₗ[ℝ] (Fin (d-1-i.val) → ℝ)) :
    ∃ e : Fin n → E, Orthonormal ℝ e ∧ ∀ i, f i (e i) = 0 := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨e,he,hf⟩ := ih (by omega) (fun i => f i.castSucc)
    let g : E →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun i => innerₗ E (e i)
    let u := (f (Fin.last n)).prod g
    have hu : 0 < Module.finrank ℝ u.ker := by
      have hh := u.finrank_range_add_finrank_ker
      have hi := Submodule.finrank_le u.range
      rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi,
        Fintype.card_fin,Fintype.card_fin] at hi
      change _ ≤ d - 1 - n + n at hi
      omega
    let j : Fin (Module.finrank ℝ u.ker) := ⟨0,hu⟩
    let x := stdOrthonormalBasis ℝ u.ker j
    have hx : ‖(x : E)‖ = 1 := (stdOrthonormalBasis ℝ u.ker).orthonormal.1 j
    have hu' : u x = 0 := LinearMap.mem_ker.mp x.property
    have h₁ : f (Fin.last n) x = 0 := congrArg Prod.fst hu'
    have h₂ : g x = 0 := congrArg Prod.snd hu'
    have h₃ (i : Fin n) : ⟪e i,(x : E)⟫ = 0 := congrFun h₂ i
    refine ⟨Fin.snoc (α := fun _ => E) e (x : E), ⟨?_,?_⟩,?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using hx
      | cast i => simpa only [Fin.snoc_castSucc] using he.1 i
    · intro i j
      cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
        simp only [Fin.snoc_last,Fin.snoc_castSucc,Fin.castSucc_inj,ne_eq]
      · simp
      · intro _
        rw [real_inner_comm,h₃]
      · intro _
        apply h₃
      · exact fun hij => he.2 hij
    · intro i
      cases i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using h₁
      | cast i => simpa only [Fin.snoc_castSucc] using hf i

private theorem product_sub_sum {ι : Type*} {D : ℝ} (hD : 0 ≤ D)
    {p a : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, 0 ≤ a i)
    (hl : ∀ i, D - a i ≤ p i) (s : Finset ι) :
    D ^ s.card * (D - ∑ i ∈ s, a i) ≤ D * ∏ i ∈ s, p i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,pow_succ,sum_insert hi,prod_insert hi]
    have hs : 0 ≤ ∑ j ∈ s, a j := sum_nonneg fun j _ => ha j
    by_cases h : D ≤ a i + ∑ j ∈ s, a j
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h)).trans
        (mul_nonneg hD (mul_nonneg (hp i) (prod_nonneg fun j _ => hp j)))
    have hh := mul_le_mul_of_nonneg_left (hl i) (show 0 ≤ D - ∑ j ∈ s, a j by linarith [ha i])
    have hn := mul_le_mul_of_nonneg_left
      (show D * (D - (a i + ∑ j ∈ s, a j)) ≤ (D - ∑ j ∈ s, a j) * p i by
        linarith only [hh,mul_nonneg (ha i) hs]) (pow_nonneg hD s.card)
    linarith only [hn,mul_le_mul_of_nonneg_right ih (hp i)]

/-- Four expansion factors have a common reference value D. Their
downward errors together cost at most D - u. Clipping each factor
at one leaves a product at least D² (D - 1 + u). -/
theorem four_expansions {D u : ℝ} (hD : 4 ≤ D) (hu : 0 ≤ u) (hu' : u ≤ 1)
    {p a : Fin 4 → ℝ} (hp : ∀ i, 1 ≤ p i) (ha : ∀ i, 0 ≤ a i)
    (hl : ∀ i, D - a i ≤ p i) (hs : ∑ i, a i ≤ D - u) :
    D^2 * (D-1+u) ≤ ∏ i, p i := by
  have hd : 0 < D := by linarith
  by_cases ht : ∀ i, D-1 ≤ p i
  · have hh := prod_le_prod₀ (s := univ) (fun _ _ => show 0 ≤ D-1 by linarith) (fun i _ => ht i)
    rw [prod_const,card_univ,Fintype.card_fin] at hh
    refine le_trans ?_ hh
    linarith only [mul_le_mul_of_nonneg_left hu' (sq_nonneg D),
      pow_le_pow_left₀ (by positivity : 0 ≤ 3*D/4) (by linarith : 3*D/4 ≤ D-1) 4,
      mul_le_mul_of_nonneg_left hD (pow_pos hd 3).le,pow_pos hd 3]
  push Not at ht
  obtain ⟨i,hi⟩ := ht
  let s := univ.erase i
  have hc : s.card = 3 := by simp [s]
  have hq := product_sub_sum hd.le (fun j => (show (0:ℝ) ≤ 1 by norm_num).trans (hp j)) ha hl s
  rw [hc,pow_succ] at hq
  have hr : D^2 * (D - ∑ j ∈ s, a j) ≤ ∏ j ∈ s, p j :=
    le_of_mul_le_mul_left (by linarith only [hq]) hd
  rw [← prod_erase_mul _ _ (mem_univ i)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (by linarith [hp i]))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have he : ∑ j ∈ s, a j + a i = ∑ j, a j := sum_erase_add _ _ (mem_univ i)
  have hc' : D - p i + u ≤ D - ∑ j ∈ s, a j := by linarith [hl i]
  nlinarith only [mul_le_mul_of_nonneg_right hc' (show 0 ≤ p i by linarith [hp i]),
    mul_nonneg (sub_nonneg.mpr (hp i)) (show 0 ≤ D-1+u-p i by linarith)]

namespace Aligned

variable {k : ℕ} {a : Index → E} {r : Index → ℝ} (h : Aligned k a r)
  (hk : 1 ≤ k) (ha : ∃ i j, a i ≠ a j)
include h hk ha

theorem radius_le (i : Index) : r i ≤ side k := by
  have ht : 1 ≤ side k := le_add_of_nonneg_left (by positivity)
  rcases h.classify hk ha with ⟨_,hr⟩|⟨_,_,hr⟩ <;> rcases hr i with hi|hi <;> linarith

private theorem directional {e : E} (he : ‖e‖ = 1) {p : ℝ} (hp : 1 ≤ p)
    (hu : energy k (variation a e) ≤ p * ∑ i, r i * ‖variation a e i‖^2) :
    side k ^ 3 - common k / side k * (∑ i, ⟪e,a i⟫^2) ≤ p := by
  let v := variation a e
  have hs : 1 ≤ side k := le_add_of_nonneg_left (by positivity)
  have ht := side_pos k
  have hc : 0 ≤ common k := by linarith [common_large hk]
  have h₀ : 0 ≤ square v := by unfold square; positivity
  obtain ⟨_,hl,hr⟩ := variation_bound h.unit he
  change _ ≤ square v at hl
  change square v ≤ ‖∑ i, v i‖ at hr
  have hd : 1 + common k * (8 - ∑ i, ⟪e,a i⟫^2) ≤ side k * p := by
    rcases h₀.eq_or_lt with hz | hz
    · linarith only [mul_le_mul_of_nonneg_left hl hc, hz,
        mul_le_mul hs hp (by norm_num) ht.le, congrArg (common k * ·) hz]
    have hm : ∑ i, r i * ‖v i‖^2 ≤ side k * square v := by
      rw [square,mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h.radius_le hk ha i) (sq_nonneg _)
    have hh := hu.trans (mul_le_mul_of_nonneg_left hm (by linarith))
    change energy k v ≤ _ at hh
    have hh' := mul_le_mul_of_nonneg_left
      (mul_le_mul (hl.trans hr) hr h₀ (norm_nonneg _)) hc
    apply le_of_mul_le_mul_right _ hz
    linarith only [hh,hh',lower k v]
  have heq : 1 + 8*common k = side k ^ 4 := by unfold common; ring
  apply le_of_mul_le_mul_left _ ht
  rw [mul_sub,←mul_assoc (side k) (_ / _),mul_div_cancel₀ _ ht.ne']
  linarith only [hd,heq]

/-- Min-max form of the expanding volume estimate. For j = 0,1,2,3,
bound the Rayleigh quotient on the kernel of 3 - j linear constraints
by p j. Taking the constraints from the top eigendirections gives the
product bound for the largest four eigenvalues clipped below at one. -/
theorem expanding_volume [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = 4)
    (f : ∀ j : Fin 4, (Index → E) →ₗ[ℝ] (Fin (3-j.val) → ℝ))
    {p : Fin 4 → ℝ} (hp : ∀ j, 1 ≤ p j)
    (hu : ∀ j v, f j v = 0 → (∀ i, ⟪v i,a i⟫ = 0) →
      energy k v ≤ p j * ∑ i, r i * ‖v i‖^2) :
    side k ^ 6 * (side k ^ 3 - 1 + 1 / side k) ≤ ∏ j, p j := by
  have hb : 3 ≤ side k := by unfold side; linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]
  have ht := side_pos k
  have hc : 0 ≤ common k := by linarith [common_large hk]
  obtain ⟨e,he,hf⟩ := orthogonal_probes hd (le_refl 4) (fun j => (f j).comp (variation a))
  have hl (j : Fin 4) :=
    h.directional hk ha (he.1 j) (hp j) (hu j _ (hf j) (variation_bound h.unit (he.1 j)).1)
  rw [show side k ^ 6 = (side k ^ 3)^2 by ring]
  refine four_expansions (by linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hb 3])
    (by positivity) (by rw [div_le_iff₀ ht]; linarith) hp (fun j => ?_) hl ?_
  · positivity
  rw [←mul_sum,sum_comm]
  have hj (i : Index) : ∑ j, ⟪e j,a i⟫^2 ≤ 1 := by
    simpa only [Real.norm_eq_abs,sq_abs,h.unit,one_pow] using
      he.sum_inner_products_le (s := univ) (a i)
  have hm := sum_le_sum (s := univ) (fun i _ => hj i)
  simp only [sum_const,card_univ,Index,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one] at hm
  refine (mul_le_mul_of_nonneg_left hm (div_nonneg hc ht.le)).trans ?_
  unfold common
  field_simp
  linarith

end Aligned

end Mettapedia.QuantumTheory.YangMills.CenteredStar
