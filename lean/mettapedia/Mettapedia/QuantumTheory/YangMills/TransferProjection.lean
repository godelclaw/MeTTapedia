import Mettapedia.QuantumTheory.YangMills.TransferSeam

/-!
# Projection onto a sector of a transfer kernel

Spatial sign changes form a finite abelian group of involutions.
A signed average of the kernels with one endpoint moved gives the
transfer in the corresponding character space. Every even trace
therefore has a positive spectral expansion, including for nontrivial
characters. Only one seam remains, regardless of the period.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset

namespace Mettapedia.QuantumTheory.YangMills.CompactTransferGap.IntegralKernel

universe u
variable {G : Type*} {X : Type u} [AddCommGroup G] [Fintype G]
    [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

/-- Symmetries acting on one row, preserving its reference measure. -/
structure SignAction (G X : Type*) [AddCommGroup G] [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) where
  act : G → X → X
  zero : ∀ x, act 0 x = x
  add : ∀ g h x, act (g+h) x = act g (act h x)
  twice : ∀ g : G, g + g = 0
  cont : ∀ g, Continuous (act g)
  mp : ∀ g, MeasurePreserving (act g) μ μ

namespace SignAction

variable (S : SignAction G X μ)

def Commutes (K : C(X × X, ℝ)) : Prop :=
  ∀ g x y, K (S.act g x, y) = K (x, S.act g y)

/-- The character is used once per term of the orbit average. -/
def project (χ : G → ℝ) (K : C(X × X, ℝ)) : C(X × X, ℝ) :=
  ⟨fun p => (∑ g, χ g * K (p.1, S.act g p.2)) / Fintype.card G, by
    have := S.cont
    fun_prop⟩

theorem symmetric (χ : G → ℝ) {K : C(X × X, ℝ)} (hs : ∀ x y, K (x,y) = K (y,x))
    (hK : S.Commutes K) (x y : X) :
    S.project χ K (x,y) = S.project χ K (y,x) := by
  simp only [project, ContinuousMap.coe_mk]
  congr 1
  refine sum_congr rfl fun g _ => ?_
  rw [hs x, hK]

theorem shift {χ : G → ℝ} (hc : ∀ g h, χ (g + h) = χ g * χ h)
    (K : C(X × X, ℝ)) (x y : X) (h : G) :
    S.project χ K (x,S.act h y) = χ h * S.project χ K (x,y) := by
  simp only [project, ContinuousMap.coe_mk, ← mul_div_assoc, mul_sum]
  congr 1
  refine (sum_congr rfl (g := fun g => χ h * (χ (g+h) * K (x,S.act (g+h) y))) ?_).trans
    (Equiv.sum_comp (Equiv.addRight h) (fun g => χ h * (χ g * K (x,S.act g y))))
  intro g _
  rw [← S.add, ← mul_assoc, ← hc, add_left_comm, S.twice, add_zero]

omit [Fintype G] in
theorem involutive (g : G) : Function.Involutive (S.act g) := fun x => by
  rw [← S.add, S.twice, S.zero]

omit [Fintype G] in
theorem change (g : G) (f : X → ℝ) :
    (∫ x, f (S.act g x) ∂μ) = ∫ x, f x ∂μ := by
  let e : X ≃ᵐ X := ⟨(S.involutive g).toPerm, (S.mp g).measurable, (S.mp g).measurable⟩
  exact (S.mp g).integral_comp e.measurableEmbedding f

variable [CompactSpace X] [BorelSpace X] [SecondCountableTopology X] [IsProbabilityMeasure μ]

theorem convolution_right (χ : G → ℝ) (P K : C(X × X, ℝ)) :
    convolution μ P (S.project χ K) = S.project χ (convolution μ P K) := by
  ext ⟨x,y⟩
  change (∫ z, P (x,z) * ((∑ g, χ g * K (z, S.act g y)) / Fintype.card G) ∂μ) =
    (∑ g, χ g * ∫ z, P (x,z) * K (z,S.act g y) ∂μ) / Fintype.card G
  simp_rw [← mul_div_assoc, mul_sum, mul_left_comm (P (x,_)) (χ _)]
  rw [integral_div, integral_finsetSum _ (fun g _ => integrable_continuous_fun _ (by fun_prop))]
  simp_rw [integral_const_mul]

theorem absorb {χ : G → ℝ} (hc : ∀ g h, χ (g + h) = χ g * χ h)
    (h0 : χ 0 = 1) (P : C(X × X, ℝ)) {K : C(X × X, ℝ)} (hK : S.Commutes K) :
    convolution μ (S.project χ P) (S.project χ K) =
      convolution μ (S.project χ P) K := by
  rw [S.convolution_right]
  ext ⟨x,y⟩
  let J := S.project χ P
  have he (g : G) : χ g * convolution μ J K (x,S.act g y) = convolution μ J K (x,y) := by
    change χ g * (∫ z, J (x,z) * K (z,S.act g y) ∂μ) =
      ∫ z, J (x,z) * K (z,y) ∂μ
    rw [← S.change g (fun z => J (x,z) * K (z,S.act g y)), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    dsimp only [J]
    rw [S.shift hc, hK, S.involutive g y, ← mul_assoc, ← mul_assoc, ← hc, S.twice, h0, one_mul]
  change (∑ g, χ g * convolution μ J K (x,S.act g y)) / Fintype.card G =
    convolution μ J K (x,y)
  simp_rw [he]
  rw [sum_const,card_univ,nsmul_eq_mul, mul_div_cancel_left₀ _ (by positivity)]

theorem convolution_left (χ : G → ℝ) (P : C(X × X, ℝ)) {K : C(X × X, ℝ)}
    (hK : S.Commutes K) :
    convolution μ (S.project χ P) K = S.project χ (convolution μ P K) := by
  ext ⟨x,y⟩
  change (∫ z, ((∑ g, χ g * P (x, S.act g z)) / Fintype.card G) * K (z,y) ∂μ) =
    (∑ g, χ g * ∫ z, P (x,z) * K (z,S.act g y) ∂μ) / Fintype.card G
  have := S.cont
  simp_rw [div_mul_eq_mul_div, sum_mul, mul_assoc]
  rw [integral_div, integral_finsetSum _ (fun g _ => integrable_continuous_fun _ (by fun_prop))]
  simp_rw [integral_const_mul]
  congr 1
  refine sum_congr rfl fun g _ => ?_
  rw [← S.change g (fun z => P (x,z) * K (z,S.act g y))]
  simp only [hK g, S.involutive g y]

theorem power {χ : G → ℝ} (hc : ∀ g h, χ (g + h) = χ g * χ h)
    (h0 : χ 0 = 1) {K : C(X × X, ℝ)} (hK : S.Commutes K) (n : ℕ) :
    kernelPower μ (S.project χ K) n = S.project χ (kernelPower μ K n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← convolution_power μ _ n 0, ← convolution_power μ K n 0, ih]
    simp only [kernelPower]
    rw [S.absorb hc h0 _ hK, S.convolution_left χ _ hK]

omit [Fintype G] in
/-- A twist on the return edge, with the time period counted in pairs. -/
def twisted (K : C(X × X, ℝ)) (n : ℕ) (g : G) : ℝ :=
  ∫ x, kernelPower μ K (n+1+n) (x,S.act g x) ∂μ

theorem projected_trace {χ : G → ℝ} (hc : ∀ g h, χ (g + h) = χ g * χ h)
    (h0 : χ 0 = 1) {K : C(X × X, ℝ)} (hs : ∀ x y, K (x,y) = K (y,x))
    (hK : S.Commutes K) (n : ℕ) :
    cycleIntegral μ (S.project χ K) n n 1 =
      (∑ g, χ g * S.twisted K n g) / Fintype.card G := by
  have hp := S.symmetric χ hs hK
  have he : cycleIntegral μ (S.project χ K) n n 1 =
      seam μ id (kernelPower μ (S.project χ K) n) := by
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    rintro ⟨x,y⟩
    simp only [ContinuousMap.one_apply,one_mul,id_eq]
    rw [kernelPower_symmetric μ _ hp n x y]
  rw [he, seam_eq _ _ hp continuous_id, S.power hc h0 hK]
  have := S.cont
  simp only [id_eq,project,ContinuousMap.coe_mk]
  rw [integral_div, integral_finsetSum _ (fun g _ => integrable_continuous_fun _ (by fun_prop))]
  simp_rw [integral_const_mul]
  rfl

/-- The nonnegative bases of the exponential sum are independent
of the time period. This statement does not require the kernel to
be a positive operator. -/
theorem character_spectrum {χ : G → ℝ} (hc : ∀ g h, χ (g + h) = χ g * χ h)
    (h0 : χ 0 = 1) {K : C(X × X, ℝ)} (hs : ∀ x y, K (x,y) = K (y,x))
    (hK : S.Commutes K) :
    ∃ (ι : Type u) (w : ι → ℝ), (∀ i, 0 ≤ w i) ∧ ∀ n : ℕ,
      HasSum (fun i => (w i)^(n+1))
        ((∑ g, χ g * S.twisted K n g) / Fintype.card G) := by
  obtain ⟨ι,_,e,_,h⟩ := even_trace μ _ (S.symmetric χ hs hK)
  refine ⟨ι,fun i => e i ^ 2,fun i => sq_nonneg _,fun n => ?_⟩
  simp_rw [← pow_mul, ← S.projected_trace hc h0 hs hK]
  exact h n

theorem character_nonneg {χ : G → ℝ} (hc : ∀ g h, χ (g + h) = χ g * χ h)
    (h0 : χ 0 = 1) {K : C(X × X, ℝ)} (hs : ∀ x y, K (x,y) = K (y,x))
    (hK : S.Commutes K) (n : ℕ) : 0 ≤ ∑ g, χ g * S.twisted K n g := by
  obtain ⟨_,_,hp,h⟩ := S.character_spectrum hc h0 hs hK
  have hh := (h n).nonneg (fun i => pow_nonneg (hp i) _)
  rwa [le_div_iff₀ (by positivity),zero_mul] at hh

omit [Fintype G] in
theorem identity {K : C(X × X, ℝ)} (hs : ∀ x y, K (x,y) = K (y,x)) (n : ℕ) :
    S.twisted K n 0 = cycleIntegral μ K n n 1 := by
  have he : S.act 0 = id := funext S.zero
  unfold twisted
  rw [he, ← seam_eq _ _ hs continuous_id]
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  rintro ⟨x,y⟩
  simp only [ContinuousMap.one_apply,one_mul,id_eq]
  rw [kernelPower_symmetric μ _ hs n x y]

omit [Fintype G] in
theorem periodic_spectrum {K : C(X × X, ℝ)} (hs : ∀ x y, K (x,y) = K (y,x)) :
    ∃ (ι : Type u) (w : ι → ℝ), (∀ i, 0 ≤ w i) ∧ ∀ n : ℕ,
      HasSum (fun i => (w i)^(n+1)) (S.twisted K n 0) := by
  obtain ⟨ι,_,e,_,h⟩ := even_trace μ _ hs
  refine ⟨ι,fun i => e i ^ 2,fun i => sq_nonneg _,fun n => ?_⟩
  simp_rw [← pow_mul, S.identity hs]
  exact h n

/-- Restrict to a single symmetry, allowing also the identity. -/
def single (g : G) : SignAction (Fin 2) X μ where
  act j := S.act (if j = 0 then 0 else g)
  zero x := S.zero x
  add i j x := by
    fin_cases i <;> fin_cases j <;> norm_num [S.zero, ← S.add, S.twice, show (1+1 : Fin 2) = 0 by decide]
  twice := by decide
  cont _ := S.cont _
  mp _ := S.mp _

omit [Fintype G] in
theorem binary_spectrum (g : G) {s : ℝ} (h : s*s = 1)
    {K : C(X × X, ℝ)} (hs : ∀ x y, K (x,y) = K (y,x))
    (hK : S.Commutes K) :
    ∃ (ι : Type u) (w : ι → ℝ), (∀ i, 0 ≤ w i) ∧ ∀ n : ℕ,
      HasSum (fun i => (w i)^(n+1)) ((S.twisted K n 0 + s * S.twisted K n g) / 2) := by
  let χ (j : Fin 2) : ℝ := if j = 0 then 1 else s
  have hc : ∀ a b, χ (a+b) = χ a * χ b := by
    intro a b
    fin_cases a <;> fin_cases b <;> norm_num [χ,h,show (1+1 : Fin 2) = 0 by decide]
  have hk : (S.single g).Commutes K := fun _ => hK _
  obtain ⟨ι,w,hp,ht⟩ := (S.single g).character_spectrum hc rfl hs hk
  refine ⟨ι,w,hp,fun n => ?_⟩
  simpa [Fin.sum_univ_two,χ,twisted,single] using ht n

omit [Fintype G] in
theorem twisted_le (g : G) {K : C(X × X, ℝ)}
    (hs : ∀ x y, K (x,y) = K (y,x)) (hK : S.Commutes K) (n : ℕ) :
    S.twisted K n g ≤ S.twisted K n 0 := by
  obtain ⟨_,_,hp,h⟩ := S.binary_spectrum g (s := -1) (by norm_num) hs hK
  linarith [(h n).nonneg (fun i => pow_nonneg (hp i) _)]

omit [Fintype G] in
/-- A twist on the bond from zero to one gives exactly the return
integral. The positivity assumption permits a ratio on that bond. -/
theorem cycle {N : ℕ} [NeZero N] (g : G) {K : C(X × X, ℝ)}
    (hs : ∀ x y, K (x,y) = K (y,x)) (hK : S.Commutes K)
    (hp : ∀ p, 0 < K p) (n : ℕ) (hn : N = 2*(n+1)) :
    (∫ U : ZMod N → X,
        (K (U 0,S.act g (U 1)) / K (U 0,U 1)) * ∏ t, K (U t,U (t+1))
        ∂Measure.pi (fun _ => μ)) = S.twisted K n g := by
  let F : C(X × X, ℝ) :=
    ⟨fun p => K (p.1,S.act g p.2) / K p, by
      have h : Continuous (fun p : X × X => (p.1,S.act g p.2)) :=
        continuous_fst.prodMk ((S.cont g).comp continuous_snd)
      exact (K.continuous.comp h).div K.continuous (fun p => (hp p).ne')⟩
  have hc := ProductMeasure.integral_cycle_length μ K 0 (n+n) (show N = 0+1+(n+n+1) by omega) F
  simp only [Nat.cast_zero, zero_add] at hc
  change (∫ U : ZMod N → X, F (U 0,U 1) * ∏ t, K (U t,U (t+1))
      ∂Measure.pi (fun _ => μ)) = _
  rw [hc,twisted,cycleIntegral,integral_prod _ (integrable_continuous_fun _ (by fun_prop))]
  rw [show n+1+n = (n+n)+1 by omega]
  apply integral_congr_ae
  filter_upwards with x
  rw [← convolution_power μ K (n+n) 0]
  change _ = ∫ y, kernelPower μ K (n+n) (x,y) * K (y,S.act g x) ∂μ
  apply integral_congr_ae
  filter_upwards with y
  change K (x,S.act g y) / K (x,y) * K (x,y) * kernelPower μ K (n+n) (y,x) =
    kernelPower μ K (n+n) (x,y) * K (y,S.act g x)
  rw [div_mul_cancel₀ _ (hp _).ne', kernelPower_symmetric μ K hs _ y x, hs x, hK, mul_comm]

end SignAction
end Mettapedia.QuantumTheory.YangMills.CompactTransferGap.IntegralKernel
