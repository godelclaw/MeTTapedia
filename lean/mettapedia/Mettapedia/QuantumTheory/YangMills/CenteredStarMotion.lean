import Mettapedia.QuantumTheory.YangMills.CenteredStar
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Motion and instability in a centered star

The scaled mean matrix has a positive quadratic form. Alignment
increases it by the square of the change, up to controlled errors
in the unnormalized rows. Every stationary configuration other
than consensus has a tangent vector of large Rayleigh quotient
for the linearized polar update.
-/

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace
open Finset

namespace Mettapedia.QuantumTheory.YangMills.CenteredStar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def form (k : ℕ) (u v : Index → E) := ∑ i, ⟪u i,row k v i⟫

def square (u : Index → E) := ∑ i, ‖u i‖ ^ 2

def energy (k : ℕ) (a : Index → E) := form k a a

theorem form_eq (k : ℕ) (u v : Index → E) :
    form k u v = common k * ⟪∑ i, u i, ∑ i, v i⟫ +
      ((k:ℝ)+1) * (∑ i, ⟪u i,v i⟫) - k * (∑ i, ⟪u i,v (opp i)⟫) := by
  simp only [form,row,drift,inner_add_right,inner_sub_right,real_inner_smul_right,
    sum_sub_distrib,sum_add_distrib,←mul_sum,sum_inner]

theorem symmetric (k : ℕ) (u v : Index → E) : form k u v = form k v u := by
  rw [form_eq,form_eq]
  have hh : ∑ i, ⟪v i,u (opp i)⟫ = ∑ i, ⟪u i,v (opp i)⟫ := by
    rw [← Equiv.sum_comp opp (fun i => ⟪v i,u (opp i)⟫)]
    simp only [opp_opp,real_inner_comm (v _) (u _)]
  rw [hh,real_inner_comm (∑ i, v i)]
  simp_rw [real_inner_comm (v _) (u _)]

theorem form_sub (k : ℕ) (u v w : Index → E) :
    form k (u-v) w = form k u w - form k v w := by
  simp only [form,Pi.sub_apply,inner_sub_left,sum_sub_distrib]

theorem energy_sub (k : ℕ) (a b : Index → E) :
    energy k (b-a) = energy k b - energy k a - 2*form k (b-a) a := by
  unfold energy
  rw [form_sub,symmetric k b (b-a),symmetric k a (b-a),form_sub,form_sub,symmetric k a b]
  ring

theorem energy_eq (k : ℕ) (a : Index → E) :
    energy k a = common k * ‖∑ i, a i‖^2 + square a +
      k / 2 * ∑ i, ‖a i - a (opp i)‖^2 := by
  have he : ∑ i, ‖a (opp i)‖^2 = ∑ i, ‖a i‖^2 :=
    Equiv.sum_comp opp (fun i => ‖a i‖^2)
  simp only [energy,form_eq,square,real_inner_self_eq_norm_sq,norm_sub_sq_real,
    sum_sub_distrib,sum_add_distrib,he,←mul_sum]
  ring

theorem lower (k : ℕ) (a : Index → E) :
    common k * ‖∑ i, a i‖^2 + square a ≤ energy k a := by
  rw [energy_eq]
  exact le_add_of_nonneg_right (by positivity)

theorem coercive (k : ℕ) (a : Index → E) : square a ≤ energy k a := by
  have hc : 0 ≤ common k := div_nonneg
    (sub_nonneg.mpr (one_le_pow₀ (by unfold side; linarith [Nat.cast_nonneg (α := ℝ) k])))
    (by norm_num)
  exact (le_add_of_nonneg_left (by positivity)).trans (lower k a)

private lemma align {x y m : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {r ε : ℝ} (hr : 0 ≤ r) (he : ‖r • y - m‖ ≤ ε) :
    -ε * ‖y-x‖ ≤ ⟪y-x,m⟫ := by
  have hp : 0 ≤ ⟪y-x,r • y⟫ := by
    rw [real_inner_smul_right,inner_sub_left,real_inner_self_eq_norm_sq]
    exact mul_nonneg hr (sub_nonneg.mpr ((real_inner_le_norm x y).trans (by rw [hx,hy];norm_num)))
  have ht := (real_inner_le_norm (y-x) (r • y - m)).trans
    (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  rw [inner_sub_right] at ht
  linarith only [ht,hp]

/-- The error is measured before normalization, allowing zero rows. -/
theorem motion (k : ℕ) {a b : Index → E} {r : Index → ℝ} {ε : ℝ}
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1)
    (hr : ∀ i, 0 ≤ r i) (he : ∀ i, ‖r i • b i - row k a i‖ ≤ ε) :
    square (b-a)/2 ≤ energy k b - energy k a + 16 * ε^2 := by
  have hstep (i : Index) :
      -‖(b-a) i‖^2/2 - 2*ε^2 ≤ 2*⟪(b-a) i,row k a i⟫ := by
    have hh := align (ha i) (hb i) (hr i) (he i)
    simp only [Pi.sub_apply]
    linarith only [hh,sq_nonneg (‖b i - a i‖ - 2*ε)]
  have hs := sum_le_sum (s := univ) (fun i _ => hstep i)
  simp only [sum_sub_distrib,←sum_div,sum_neg_distrib,sum_const,card_univ,Index,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,←mul_sum] at hs
  have hc := coercive k (b-a)
  rw [energy_sub] at hc
  unfold square form at *
  linarith only [hc,hs]

def variation (a : Index → E) : E →ₗ[ℝ] (Index → E) where
  toFun e i := e - ⟪e,a i⟫ • a i
  map_add' x y := by
    funext i
    simp only [inner_add_left,add_smul,Pi.add_apply]
    abel
  map_smul' t x := by
    funext i
    simp only [real_inner_smul_left,RingHom.id_apply,Pi.smul_apply,smul_sub,smul_smul]

theorem variation_apply (a : Index → E) (e : E) (i : Index) :
    variation a e i = e - ⟪e,a i⟫ • a i := rfl

theorem variation_bound {a : Index → E} (ha : ∀ i, ‖a i‖ = 1) {e : E} (he₀ : ‖e‖ = 1) :
    let v := variation a e
    (∀ i, ⟪v i,a i⟫ = 0) ∧ 8 - (∑ i, ⟪e,a i⟫^2) ≤ square v ∧ square v ≤ ‖∑ i, v i‖ := by
  let v := variation a e
  have he (i) : ‖v i‖^2 = 1 - ⟪e,a i⟫^2 := by
    simp only [v,variation_apply,norm_sub_sq_real,he₀,norm_smul,ha,Real.norm_eq_abs,
      mul_one,sq_abs,real_inner_smul_right]
    ring
  change (∀ i, ⟪v i,a i⟫ = 0) ∧ 8 - (∑ i, ⟪e,a i⟫^2) ≤ square v ∧ square v ≤ ‖∑ i, v i‖
  refine ⟨fun i => ?_,?_,?_⟩
  · simp [v,variation_apply,inner_sub_left,real_inner_smul_left,ha]
  · simp only [square,he,sum_sub_distrib,sum_const,card_univ,Index,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_ofNat]
    linarith
  · have hh (i : Index) : ‖v i‖^2 = ⟪e,v i⟫ := by
      rw [he]
      simp only [v,variation_apply,inner_sub_right,real_inner_self_eq_norm_sq,he₀,real_inner_smul_right]
      ring
    simp only [square,hh,←inner_sum]
    exact (real_inner_le_norm _ _).trans (by rw [he₀,one_mul])

theorem tangent {a : Index → E} (ha : ∀ i, ‖a i‖ = 1)
    (b : OrthonormalBasis (Fin 4) ℝ E) :
    ∃ v : Index → E, (∀ i, ⟪v i,a i⟫ = 0) ∧ 6 ≤ square v ∧ square v ≤ ‖∑ i, v i‖ := by
  obtain ⟨j,hj⟩ : ∃ j, ∑ i, ⟪b j,a i⟫^2 ≤ 2 := by
    by_contra! h
    have hs := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun j _ => h j)
    rw [sum_comm (f := fun j i => ⟪b j,a i⟫^2)] at hs
    simp only [b.sum_sq_inner_right,ha,sum_const,card_univ,Index,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_ofNat] at hs
    norm_num at hs
  obtain ⟨hv,hl,hr⟩ := variation_bound ha (b.norm_eq_one j)
  exact ⟨_,hv,by linarith,hr⟩

/-- Two arbitrary linear constraints on the tangent perturbation
still leave a large component in the common direction. -/
theorem tangent_constrained [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = 4)
    {a : Index → E} (ha : ∀ i, ‖a i‖ = 1) (f : (Index → E) →ₗ[ℝ] (Fin 2 → ℝ)) :
    ∃ v : Index → E, f v = 0 ∧ (∀ i, ⟪v i,a i⟫ = 0) ∧
      4 ≤ square v ∧ square v ≤ ‖∑ i, v i‖ := by
  let g := f.comp (variation a)
  have he : 2 ≤ Module.finrank ℝ g.ker := by
    have hh := g.finrank_range_add_finrank_ker
    have hi := Submodule.finrank_le g.range
    rw [Module.finrank_pi,Fintype.card_fin] at hi
    omega
  let m := Module.finrank ℝ g.ker
  let b := stdOrthonormalBasis ℝ g.ker
  let w : Fin m → E := g.ker.subtypeₗᵢ ∘ b
  have hw : Orthonormal ℝ w := b.orthonormal.comp_linearIsometry _
  have hx (i : Index) : ∑ j, ⟪w j,a i⟫^2 ≤ 1 := by
    simpa only [Real.norm_eq_abs,sq_abs,ha,one_pow] using
      hw.sum_inner_products_le (s := univ) (a i)
  have hn : (2:ℝ) ≤ m := by exact_mod_cast he
  let _ : NeZero m := ⟨ne_of_gt (show 0 < m from lt_of_lt_of_le (by decide : 0 < 2) he)⟩
  obtain ⟨j,hj⟩ : ∃ j, ∑ i, ⟪w j,a i⟫^2 ≤ 4 := by
    by_contra! h
    have hs := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun j _ => h j)
    rw [sum_comm (f := fun j i => ⟪w j,a i⟫^2)] at hs
    have hh := hs.trans_le (sum_le_sum (s := univ) (fun i _ => hx i))
    simp only [sum_const,card_univ,Index,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hh
    linarith
  obtain ⟨hv,hl,hr⟩ := variation_bound ha (hw.1 j)
  have hf : f (variation a (w j)) = 0 := LinearMap.mem_ker.mp (b j).property
  exact ⟨_,hf,hv,by linarith,hr⟩

private theorem Aligned.gain {k : ℕ} (hk : 1 ≤ k) {a : Index → E} {r : Index → ℝ}
    (h : Aligned k a r) (ha : ∃ i j, a i ≠ a j) {v : Index → E} {d t : ℝ}
    (ht₀ : 0 ≤ t) (hd : 0 < d) (hc₀ : t*(2*side k) ≤ common k*d)
    (hl : d ≤ square v) (hr : square v ≤ ‖∑ i, v i‖) :
    t * (∑ i, r i * ‖v i‖^2) < energy k v := by
  have hh : ∑ i, r i * ‖v i‖^2 ≤ 2*side k * square v := by
    rw [square,mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h.upper ha i) (sq_nonneg _)
  have hc := common_large hk
  have ht := side_pos k
  have hp : 0 ≤ common k := by linarith
  have hs : 0 ≤ square v := by linarith
  have he : d*square v ≤ ‖∑ i, v i‖^2 := by
    rw [sq]
    exact mul_le_mul (hl.trans hr) hr hs (by positivity)
  linarith only [hl,hd,lower k v,mul_le_mul_of_nonneg_right hc₀ hs,
    mul_le_mul_of_nonneg_left hh ht₀,
    mul_le_mul_of_nonneg_left he hp]

/-- The polar differential at an aligned star is symmetric for the
tangent metric with diagonal weights r. Its numerator on tangent
vectors is the energy. -/
theorem Aligned.expanding {k : ℕ} (hk : 1 ≤ k) {a : Index → E} {r : Index → ℝ}
    (h : Aligned k a r) (ha : ∃ i j, a i ≠ a j) (b : OrthonormalBasis (Fin 4) ℝ E) :
    ∃ v : Index → E, (∀ i, ⟪v i,a i⟫ = 0) ∧ 6 ≤ square v ∧
      10 * (∑ i, r i * ‖v i‖^2) ≤ energy k v := by
  obtain ⟨v,hv,hl,hr⟩ := tangent h.unit b
  refine ⟨v,hv,hl,?_⟩
  exact (h.gain hk ha (by norm_num) (by norm_num : (0:ℝ) < 6)
    (by linarith [common_large hk]) hl hr).le

/-- A min-max bound uniform in two linear constraints. It forces at
least three eigenvalues above the indicated threshold. -/
theorem Aligned.three [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = 4)
    {k : ℕ} (hk : 1 ≤ k) {a : Index → E} {r : Index → ℝ}
    (h : Aligned k a r) (ha : ∃ i j, a i ≠ a j)
    (f : (Index → E) →ₗ[ℝ] (Fin 2 → ℝ)) :
    ∃ v : Index → E, f v = 0 ∧ (∀ i, ⟪v i,a i⟫ = 0) ∧ 4 ≤ square v ∧
      (side k)^3 / 5 * (∑ i, r i * ‖v i‖^2) < energy k v := by
  obtain ⟨v,hf,hv,hl,hr⟩ := tangent_constrained hd h.unit f
  have ht : 3 ≤ side k := by unfold side; linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]
  refine ⟨v,hf,hv,hl,h.gain hk ha (by positivity) (by norm_num : (0:ℝ) < 4) ?_ hl hr⟩
  unfold common
  linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) ht 4]

theorem volume_gain {k : ℕ} (hk : 1 ≤ k) :
    (11:ℝ)/10 * (side k)^4 < 3/5 * ((side k)^3/5)^3 := by
  have ht : 3 ≤ side k := by unfold side; linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) ht 5
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ side k ^ 4),
    show 0 < side k ^ 4 by positivity]

theorem energy_unit (k : ℕ) {a : Index → E} (ha : ∀ i, ‖a i‖ = 1) :
    energy k a ≤ 8*((side k)^4+2*k) := by
  have hh : ‖∑ i, a i‖ ≤ 8 := (norm_sum_le _ _).trans (by simp [ha,Index])
  have hc : 0 ≤ common k := div_nonneg
    (sub_nonneg.mpr (one_le_pow₀ (by unfold side; linarith [Nat.cast_nonneg (α := ℝ) k])))
    (by norm_num)
  have he : -8 ≤ ∑ i, ⟪a i,a (opp i)⟫ := by
    have hi (i : Index) : -1 ≤ ⟪a i,a (opp i)⟫ := by
      have hh := abs_real_inner_le_norm (a i) (a (opp i))
      simp only [ha,one_mul] at hh
      exact (abs_le.mp hh).1
    simpa [Index] using sum_le_sum (s := univ) (fun i _ => hi i)
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 2) hc
  simp only [energy,form_eq,real_inner_self_eq_norm_sq,ha,one_pow,sum_const,
    card_univ,Index,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  have hs : 64 * common k = 8*(side k)^4-8 := by unfold common; ring
  linarith only [ht,hs,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) k)]

/-- The entire cost of motion is bounded by the energy range and
the sum of squared unnormalized errors, with no factor per layer. -/
theorem history (k N : ℕ) {a : ℕ → Index → E} {r : ℕ → Index → ℝ} {ε : ℕ → ℝ}
    (ha : ∀ j i, ‖a j i‖ = 1) (hr : ∀ j < N, ∀ i, 0 ≤ r j i)
    (he : ∀ j < N, ∀ i, ‖r j i • a (j+1) i - row k (a j) i‖ ≤ ε j) :
    ∑ j ∈ range N, square (a (j+1) - a j) ≤
      16*((side k)^4+2*k) + 32 * ∑ j ∈ range N, ε j^2 := by
  have hh := sum_le_sum (s := range N) (fun j hj => motion k (ha j) (ha (j+1))
    (hr j (mem_range.mp hj)) (he j (mem_range.mp hj)))
  rw [← sum_div,sum_add_distrib,sum_range_sub (fun j => energy k (a j)),← mul_sum] at hh
  have hc : 0 ≤ energy k (a 0) := le_trans (by unfold square; positivity) (coercive _ _)
  linarith only [hc,hh,energy_unit k (ha N)]

end Mettapedia.QuantumTheory.YangMills.CenteredStar
