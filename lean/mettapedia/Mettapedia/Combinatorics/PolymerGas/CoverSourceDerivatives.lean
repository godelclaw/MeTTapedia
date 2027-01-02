import Mettapedia.Analysis.TaylorMajorant
import Mettapedia.Combinatorics.PolymerGas.CoverSource
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm

/-!
# Real source derivatives of regular log coefficients

A mixed difference quotient is an ordinary directional tensor evaluated
at a nearby point. This relates weighted finite switches to derivatives
of the logarithm on real neighborhoods.

Increasing the number of switches while keeping only subsets up to a
fixed degree gives factorial weights for the operator norms of the
derivatives. The number of switches may exceed the degree of smoothness.
-/

noncomputable section
set_option autoImplicit false

open Filter Finset Topology Mettapedia.Analysis
open scoped Classical

namespace Mettapedia.Combinatorics.PolymerGas

namespace SubsetExpansion

variable {K : Type*} [DecidableEq K] {T : Finset K}

theorem coefficient_eq_of_subset {A : Type*} [AddCommGroup A] {f g : Finset K → A}
    (h : ∀ S ⊆ T, f S = g S) : coefficient f T = coefficient g T := by
  have he : (fun S => f (S ∩ T)) = fun S => g (S ∩ T) :=
    funext fun _ => h _ inter_subset_right
  simpa only [coefficient_restrict, Subset.refl, ite_true]
    using congrArg (fun u => coefficient u T) he

theorem coefficient_insert {A : Type*} [AddCommGroup A] (f : Finset K → A)
    {i : K} (hi : i ∉ T) :
    coefficient f (insert i T) =
      coefficient (fun S => f (insert i S)) T - coefficient f T := by
  have he : coefficient (fun S => f (insert i S) - f S) T =
      coefficient (zeta (fun S => coefficient f (insert i S))) T := by
    refine coefficient_eq_of_subset fun S hS => ?_
    have h := zeta_coefficient f (insert i S)
    unfold zeta at h ⊢
    rw [sum_powerset_insert (notMem_mono hS hi),
      show ∑ R ∈ S.powerset, coefficient f R = f S from zeta_coefficient f S] at h
    exact sub_eq_of_eq_add (h.symm.trans (add_comm _ _))
  rw [coefficient_zeta] at he
  change _ = ((coefficient (fun S => f (insert i S))) - coefficient f) T
  rw [← coefficient_sub]
  exact he.symm

theorem coefficient_deriv {f : ℝ → Finset K → ℝ} {a : Finset K → ℝ} {x : ℝ}
    (h : ∀ S ⊆ T, HasDerivAt (fun t => f t S) (a S) x) :
    HasDerivAt (fun t => coefficient (f t) T) (coefficient a T) x := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rw [show (fun t => coefficient (f t) T) =
          fun t => f t T - ∑ U : ↥(T.powerset.erase T), coefficient (f t) U.val by
          funext t; rw [coefficient], coefficient]
    refine (h T Subset.rfl).sub (HasDerivAt.fun_sum fun U _ => ?_)
    have hu := mem_erase.mp U.property
    have hs := mem_powerset.mp hu.2
    exact ih U.val (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hu.1⟩) fun S hS => h S (hS.trans hs)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Values at the vertices of a parallelepiped, allowing repeated
directions in the list of increments. -/
def corners (v : K → E) (f : E → ℝ) (x : E) (h : ℝ) (T : Finset K) : ℝ :=
  f (x + h • ∑ i ∈ T, v i)

theorem corners_insert (v : K → E) (f : E → ℝ) (x : E) (h : ℝ) {i : K} (hi : i ∉ T) :
    coefficient (corners v f x h) (insert i T) =
      coefficient (corners v f (x + h • v i) h) T - coefficient (corners v f x h) T := by
  rw [coefficient_insert _ hi]
  congr 1
  apply coefficient_eq_of_subset
  intro S hs
  rw [corners, corners, sum_insert (notMem_mono hs hi), smul_add, add_assoc]

theorem corners_deriv (v : K → E) (f : E → ℝ) (x : E) (h : ℝ) (T : Finset K)
    (u : E) (s : ℝ)
    (hf : ∀ S ⊆ T, DifferentiableAt ℝ f (x + s • u + h • ∑ i ∈ S, v i)) :
    HasDerivAt (fun t => coefficient (corners v f (x + t • u) h) T)
      (coefficient (corners v (fun z => fderiv ℝ f z u) (x + s • u) h) T) s := by
  refine coefficient_deriv (f := fun t => corners v f (x + t • u) h) fun S hS => ?_
  have hd : HasDerivAt (fun t : ℝ => x + t • u + h • ∑ i ∈ S, v i) u s := by
    simpa using (((hasDerivAt_id' s).smul_const u).const_add x).add_const
      (h • ∑ i ∈ S, v i)
  exact (hf S hS).hasFDerivAt.comp_hasDerivAt s hd

private theorem intermediate (v : K → E) (f : E → ℝ) (T : Finset K)
    {i : K} (hi : i ∉ T) (x : E) {h : ℝ} (hh : 0 < h)
    (hf : ∀ t ∈ Set.Icc (0:ℝ) h, ∀ S ⊆ T,
      DifferentiableAt ℝ f (x + t • v i + h • ∑ j ∈ S, v j)) :
    ∃ t ∈ Set.Ioo (0:ℝ) h, coefficient (corners v f x h) (insert i T) =
      h * coefficient (corners v (fun z => fderiv ℝ f z (v i)) (x + t • v i) h) T := by
  let F (t : ℝ) := coefficient (corners v f (x + t • v i) h) T
  let G (t : ℝ) := coefficient (corners v (fun z => fderiv ℝ f z (v i)) (x + t • v i) h) T
  have hd (t) (ht : t ∈ Set.Icc (0:ℝ) h) : HasDerivAt F (G t) t :=
    corners_deriv _ _ _ _ _ _ _ (hf t ht)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F G hh
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Set.Ioo_subset_Icc_self hs))
  rw [sub_zero, eq_div_iff hh.ne', mul_comm] at he
  exact ⟨t, ht, by simpa [F, G, corners_insert v f x h hi] using he.symm⟩

private theorem image_init {n : ℕ} (m : Fin (n+1) → K) :
    univ.image m = insert (m (Fin.last n)) (univ.image (Fin.init m)) := by
  ext i
  simp only [mem_image, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨j,rfl⟩
    cases j using Fin.lastCases with
    | last => exact Or.inl rfl
    | cast j => exact Or.inr ⟨j,rfl⟩
  · rintro (rfl|⟨j,rfl⟩)
    · exact ⟨_,rfl⟩
    · exact ⟨j.castSucc,rfl⟩

variable {α : Type*} {l : Filter α} {y : α → E} {h : α → ℝ} {x : E}

omit [DecidableEq K] in
private theorem moving_interval [Fintype K] (v : K → E) (u : E)
    {f : E → ℝ} (hf : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z)
    (hy : Tendsto y l (𝓝 x)) (hh : Tendsto h l (𝓝 0)) :
    ∀ᶠ a in l, ∀ t ∈ Set.Icc (0:ℝ) (h a), ∀ S : Finset K,
      DifferentiableAt ℝ f (y a + t • u + h a • ∑ j ∈ S, v j) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hf
  have hw (S : Finset K) : Tendsto
      (fun a => dist (y a + h a • ∑ j ∈ S, v j) x + h a * ‖u‖) l (𝓝 0) := by
    simpa using (((hy.add (hh.smul (tendsto_const_nhds
      (x := ∑ j ∈ S, v j)))).dist (tendsto_const_nhds (x := x))).add (hh.mul_const ‖u‖))
  have hz : ∀ᶠ a in l, ∀ S : Finset K,
      dist (y a + h a • ∑ j ∈ S, v j) x + h a * ‖u‖ < r :=
    eventually_all.mpr fun S => (hw S).eventually (gt_mem_nhds hr)
  filter_upwards [hz] with a ha
  intro t ht S
  apply hball
  rw [Metric.mem_ball, add_right_comm]
  refine lt_of_le_of_lt ?_ (ha S)
  apply (dist_triangle _ (y a + h a • ∑ j ∈ S, v j) _).trans
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, add_comm]
  exact add_le_add_right (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)) _

/-- The base point may move with the difference length. In particular
this argument does not require a bound on a derivative of order n+1. -/
theorem tendsto_coefficient [Fintype K] (v : K → E) {f : E → ℝ} {n : ℕ}
    (m : Fin n → K) (hm : Function.Injective m)
    {s : Set E} (hs : IsOpen s) (hx : x ∈ s) (hf : ContDiffOn ℝ n f s)
    (hy : Tendsto y l (𝓝 x)) (hh : Tendsto h l (𝓝 0)) (hp : ∀ᶠ a in l, 0 < h a) :
    Tendsto (fun a => coefficient (corners v f (y a) (h a)) (univ.image m) / (h a)^n)
      l (𝓝 (iteratedFDeriv ℝ n f x (v ∘ m))) := by
  induction n generalizing f y with
  | zero =>
    have he (H : Finset K → ℝ) : coefficient H ∅ = H ∅ := by
      simpa [zeta] using zeta_coefficient H ∅
    simpa [he, corners, iteratedFDeriv_zero_apply, Function.comp_def] using
      (hf.continuousOn.continuousAt (hs.mem_nhds hx)).tendsto.comp hy
  | succ n ih =>
    let i := m (Fin.last n)
    let T := univ.image (Fin.init m)
    have hi : i ∉ T := by
      intro hi
      obtain ⟨j,_,hj⟩ := mem_image.mp hi
      exact j.castSucc_ne_last (hm hj)
    let g (z : E) := fderiv ℝ f z (v i)
    have hd := hf.fderiv_of_isOpen (m := n) hs (by simp)
    have hg : ContDiffOn ℝ n g s := hd.clm_apply contDiffOn_const
    have hu : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z := by
      filter_upwards [hs.eventually_mem hx] with z hz
      exact (hf.differentiableOn (by simp) z hz).differentiableAt (hs.mem_nhds hz)
    let P (a : α) (t : ℝ) := t ∈ Set.Ioo 0 (h a) ∧
      coefficient (corners v f (y a) (h a)) (insert i T) =
        h a * coefficient (corners v g (y a + t • v i) (h a)) T
    have hP : ∀ᶠ a in l, ∃ t, P a t := by
      filter_upwards [hp, moving_interval v (v i) hu hy hh] with a ha hd'
      exact intermediate v f T hi (y a) ha fun t ht S _ => hd' t ht S
    let c (a : α) := if H : ∃ t, P a t then H.choose else 0
    have hc : ∀ᶠ a in l, P a (c a) := hP.mono fun a ha =>
      by rw [show c a = ha.choose from dite_eq_left ha]; exact ha.choose_spec
    have hc0 : Tendsto c l (𝓝 0) := squeeze_zero' (hc.mono fun _ ha => ha.1.1.le)
      (hc.mono fun _ ha => ha.1.2.le) hh
    have ht : Tendsto (fun a => y a + c a • v i) l (𝓝 x) := by
      simpa using hy.add (hc0.smul (tendsto_const_nhds (x := v i)))
    have hj : iteratedFDeriv ℝ (n+1) f x (v ∘ m) =
        iteratedFDeriv ℝ n g x (v ∘ Fin.init m) := by
      rw [iteratedFDeriv_succ_apply_right]
      have he := iteratedFDerivWithin_clm_apply_const_apply hs.uniqueDiffOn hd
        (i := n) le_rfl hx (u := v i) (m := v ∘ Fin.init m)
      rw [iteratedFDerivWithin_of_isOpen n hs hx,
        iteratedFDerivWithin_of_isOpen n hs hx] at he
      exact he.symm
    rw [hj, image_init m]
    refine (ih (Fin.init m) (hm.comp (Fin.castSucc_injective _)) hg ht).congr' ?_
    filter_upwards [hc] with a ha
    change _ = coefficient (corners v f (y a) (h a)) (insert i T) / (h a)^(n+1)
    rw [ha.2, pow_succ]
    have hh0 : h a ≠ 0 := (ha.1.1.trans ha.1.2).ne'
    unfold T
    field_simp

def radius (K : Type*) [DecidableEq K] (h : ℝ) : UnionWeight K where
  toFun S := (max 1 h⁻¹)^S.card
  one_le _ := one_le_pow₀ (le_max_left _ _)
  empty := by simp
  union_le S T := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (le_max_left _ _) (card_union_le _ _)

variable [Fintype K]

theorem tendsto_weighted (v : K → E) {f : E → ℝ} {n : ℕ} (m : Fin n → K)
    (hm : Function.Injective m) (hf : ContDiffAt ℝ n f x) :
    Tendsto (fun h => radius K h (univ.image m) *
      |coefficient (corners v f x h) (univ.image m)|) (𝓝[>] (0:ℝ))
      (𝓝 |iteratedFDeriv ℝ n f x (v ∘ m)|) := by
  obtain ⟨s,hs,hfs⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨u,hu,ho,hx⟩ := mem_nhds_iff.mp hs
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have he := (tendsto_coefficient v m hm ho hx (hfs.mono hu) tendsto_const_nhds hh hp).abs
  refine he.congr' ?_
  filter_upwards [hp, hh.eventually (gt_mem_nhds zero_lt_one)] with h hpos hone
  rw [abs_div, abs_pow, abs_of_pos hpos]
  simp only [radius, card_image_of_injective _ hm,
    card_univ, Fintype.card_fin, max_eq_right (one_le_inv₀ hpos |>.mpr hone.le), inv_pow,
    div_eq_mul_inv, mul_comm]

private def enumeration (S : Finset K) (j : Fin S.card) := (S.equivFin.symm j).val

omit [Fintype K] [DecidableEq K] in
private lemma enumeration_injective (S : Finset K) : Function.Injective (enumeration S) :=
  Subtype.val_injective.comp S.equivFin.symm.injective

omit [Fintype K] in
private lemma image_enumeration (S : Finset K) : univ.image (enumeration S) = S := by
  ext i
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact (S.equivFin.symm j).2
  exact mem_image.mpr ⟨S.equivFin ⟨i,h⟩, mem_univ _, by simp [enumeration]⟩

/-- Sum over all sublists of the given directions including the empty
list. The order used to enumerate each sublist is immaterial for smooth
functions. -/
def jetMass (v : K → E) (f : E → ℝ) (x : E) : ℝ :=
  ∑ S : Finset K,
    |iteratedFDeriv ℝ S.card f x (fun j => v (S.equivFin.symm j).val)|

theorem tendsto_sourceNorm (v : K → E) {f : E → ℝ}
    (hf : ContDiffAt ℝ (Fintype.card K) f x) :
    Tendsto (fun h => sourceNorm (radius K h) (corners v f x h)) (𝓝[>] (0:ℝ))
      (𝓝 (jetMass v f x)) := by
  unfold sourceNorm jetMass
  apply tendsto_finsetSum
  intro S _
  have hh := tendsto_weighted v _ (enumeration_injective S)
    (hf.of_le (by exact_mod_cast S.card_le_univ))
  rw [image_enumeration] at hh
  exact hh

omit [DecidableEq K] in
theorem jetMass_le {v : K → E} {C : ℝ} {f : E → ℝ} (hv : ∀ j, ‖v j‖ ≤ 1)
    (hf : ∀ k : ℕ, k ≤ Fintype.card K → ‖iteratedFDeriv ℝ k f x‖ ≤ C) :
    jetMass v f x ≤ 2 ^ Fintype.card K * C := by
  unfold jetMass
  apply le_trans (b := ∑ _S : Finset K, C)
  · apply sum_le_sum
    intro S _
    rw [← Real.norm_eq_abs]
    refine ((iteratedFDeriv ℝ S.card f x).le_opNorm _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hf _ S.card_le_univ)
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hv _)
  · simp [Fintype.card_finset]

end SubsetExpansion

open SubsetExpansion

variable {V K X E : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : V → E → ℝ} {x : E} (supp : V → Finset X)

omit [Fintype V] in
private theorem smooth_coefficient {F : E → Finset V → ℝ}
    (h : ∀ S, ContDiffAt ℝ n (fun y => F y S) x) (S : Finset V) :
    ContDiffAt ℝ n (fun y => coefficient (F y) S) x := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rw [show (fun y => coefficient (F y) S) =
          fun y => F y S - ∑ U : ↥(S.powerset.erase S), coefficient (F y) U.val by
          funext y; rw [coefficient]]
    refine (h S).sub (ContDiffAt.sum fun U _ => ?_)
    have hu := mem_erase.mp U.property
    exact ih U.val (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hu.2,hu.1⟩)

theorem smooth_regularLog (hf : ∀ i, ContDiffAt ℝ n (f i) x)
    (hpos : ∀ L, 0 < partitionFunction (plaquetteGraph supp) (fun i => f i x) L)
    (S : Finset V) : ContDiffAt ℝ n (fun y => regularLog supp (fun i => f i y) S) x := by
  apply smooth_coefficient (F := fun y => activatedLogPartition (plaquetteGraph supp)
    (fun i => f i y) univ)
  intro L
  refine ContDiffAt.log ?_ (hpos _).ne'
  unfold partitionFunction
  apply ContDiffAt.sum
  intro I hI
  by_cases hh : IsCompatible (plaquetteGraph supp) I
  · simp only [hh, ite_true]
    clear hI hh
    induction I using Finset.induction_on with
    | empty => simp only [prod_empty]; exact contDiffAt_const
    | @insert i I hi ih =>
      simp only [prod_insert hi]
      exact (hf i).mul ih
  · simp only [hh, ite_false]
    exact contDiffAt_const

/-- Sublist bound at a point. Every order, including the value,
uses the same coefficient of the scalar comparison gas. -/
theorem regularLog_jetMass (W : UnionWeight V) {a ρ : V → ℝ} {δ : ℝ}
    (hne : ∀ i, (supp i).Nonempty) (hρ : ∀ i, 0 ≤ ρ i)
    (hδ : 0 ≤ δ) (hit : ∀ z, ∑ i : V with z ∈ supp i, W {i} * ρ i * Real.exp (a i) ≤ δ)
    (hsize : ∀ i, (supp i).card * δ ≤ a i) (v : K → E)
    (hf : ∀ i, ContDiffAt ℝ (Fintype.card K) (f i) x)
    (hv : ∀ i, jetMass v (f i) x < ρ i) (S : Finset V) :
    ContDiffAt ℝ (Fintype.card K) (fun y => regularLog supp (fun i => f i y) S) x ∧
    jetMass v (fun y => regularLog supp (fun i => f i y) S) x ≤
      |regularLog supp (-ρ) S| := by
  have he := (regularLog_source_envelope (K := K) supp W hne hρ hδ hit hsize).2
  have hh : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i,
      sourceNorm (radius K h) (corners v (f i) x h) ≤ ρ i :=
    eventually_all.mpr fun i => ((tendsto_sourceNorm v (hf i)).eventually
      (gt_mem_nhds (hv i))).mono fun _ hz => hz.le
  have hpos : ∀ L, 0 < partitionFunction (plaquetteGraph supp) (fun i => f i x) L := by
    obtain ⟨h,ht⟩ := hh.exists
    simpa [corners] using (he _ _ ht).1 ∅
  have hout := smooth_regularLog supp hf hpos S
  refine ⟨hout, le_of_tendsto (tendsto_sourceNorm v hout) ?_⟩
  filter_upwards [hh] with h ht
  exact (he _ _ ht).2 S

theorem iterated_le_jetMass {f : E → ℝ} (hf : ContDiffAt ℝ n f x) (v : Fin n → E) :
    |iteratedFDeriv ℝ n f x v| ≤ jetMass v f x := by
  have hh := tendsto_weighted v id Function.injective_id hf
  have h' : ContDiffAt ℝ (Fintype.card (Fin n)) f x := by simpa
  refine le_of_tendsto_of_tendsto hh (tendsto_sourceNorm v h') ?_
  exact Eventually.of_forall fun h => single_le_sum
    (f := fun S => radius (Fin n) h S * |coefficient (corners v f x h) S|)
    (fun S _ => mul_nonneg (zero_le_one.trans ((radius (Fin n) h).one_le S)) (abs_nonneg _))
    (mem_univ _)

private lemma multilinear_unit {F : E [×n]→L[ℝ] ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ v : Fin n → E, (∀ j, ‖v j‖ ≤ 1) → |F v| ≤ M) :
    ‖F‖ ≤ M := by
  refine ContinuousMultilinearMap.opNorm_le_bound hM fun v => ?_
  let u := fun j => ‖v j‖⁻¹ • v j
  have hu (j) : ‖u j‖ ≤ 1 := by
    by_cases hz : v j = 0
    · simp [u,hz]
    simp [u,norm_smul, hz]
  have he : F (fun j => ‖v j‖ • u j) = F v := by
    refine congrArg F (funext fun j => ?_)
    by_cases hz : v j = 0
    · simp [hz]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) _
  rw [← he, F.map_smul_univ, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (prod_nonneg fun _ _ => norm_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (h u hu) (by positivity)

/-- Use the same scalar envelope for values and all derivatives up to
order n. The factor 2^n counts the source sublists and is independent
of both the number of polymer labels and the volume. -/
theorem regularLog_derivatives (W : UnionWeight V) {a ρ C : V → ℝ} {δ : ℝ}
    (hne : ∀ i, (supp i).Nonempty) (hρ : ∀ i, 0 ≤ ρ i)
    (hδ : 0 ≤ δ) (hit : ∀ z, ∑ i : V with z ∈ supp i, W {i} * ρ i * Real.exp (a i) ≤ δ)
    (hsize : ∀ i, (supp i).card * δ ≤ a i)
    (hf : ∀ i, ContDiffAt ℝ n (f i) x) (hc : ∀ i, 2^n * C i < ρ i)
    (hb : ∀ i, ∀ k : ℕ, k ≤ n → ‖iteratedFDeriv ℝ k (f i) x‖ ≤ C i) :
    (∀ z, ∑ S ∈ connectedPlaquettes supp with z ∈ plaquetteSupport supp S,
      W S * |regularLog supp (-ρ) S| ≤ δ) ∧
    ∀ S, ContDiffAt ℝ n (fun y => regularLog supp (fun i => f i y) S) x ∧
      ∀ k : ℕ, k ≤ n → ‖iteratedFDeriv ℝ k
        (fun y => regularLog supp (fun i => f i y) S) x‖ ≤ |regularLog supp (-ρ) S| := by
  refine ⟨(regularLog_source_envelope (K := Fin n) supp W hne hρ hδ hit hsize).1, fun S => ?_⟩
  have h (k : ℕ) (hk : k ≤ n) (v : Fin k → E) (hv : ∀ j, ‖v j‖ ≤ 1) :
      ContDiffAt ℝ k (fun y => regularLog supp (fun i => f i y) S) x ∧
      jetMass v (fun y => regularLog supp (fun i => f i y) S) x ≤
        |regularLog supp (-ρ) S| := by
    have hu : Fintype.card (Fin k) ≤ n := by simpa
    have he := regularLog_jetMass supp W hne hρ hδ hit hsize v
      (fun i => (hf i).of_le (by exact_mod_cast hu)) (fun i => ?_) S
    · simpa only [Fintype.card_fin] using he
    · have hC := (norm_nonneg _).trans (hb i 0 (Nat.zero_le _))
      refine lt_of_le_of_lt (jetMass_le hv
        (fun k hk => hb i k (hk.trans hu))) (lt_of_le_of_lt ?_ (hc i))
      gcongr; norm_num
  refine ⟨(h n le_rfl 0 (by simp)).1, fun k hk => multilinear_unit (abs_nonneg _) ?_⟩
  intro v hv
  obtain ⟨hs,hj⟩ := h k hk v hv
  exact (iterated_le_jetMass hs v).trans hj

namespace SubsetExpansion

/-- Entries above order n need no interpretation as derivatives. -/
def truncate (n : ℕ) (f : Finset K → ℝ) :=
  zeta (fun T => if T.card ≤ n then coefficient f T else 0)

omit [Fintype K] in
lemma truncate_eq {f : Finset K → ℝ} {S : Finset K} (h : S.card ≤ n) :
    truncate n f S = f S := by
  refine Eq.trans ?_ (zeta_coefficient f S)
  exact sum_congr rfl fun _ ht => ite_eq_left ((card_le_card (mem_powerset.mp ht)).trans h)

def localBudget (n : ℕ) (r : ℝ) (M : ℕ → ℝ) (T : Finset K) :=
  if T.card ≤ n then r^T.card * M T.card else 0

def switchCost (N n : ℕ) (r : ℝ) (M : ℕ → ℝ) :=
  ∑ k ∈ range (n+1), (N.choose k : ℝ) * (r/N)^k * M k

lemma zeta_budget {N : ℕ} (hN : n ≤ N) (r : ℝ) (M : ℕ → ℝ) :
    zeta (localBudget n (r/N) M) (univ : Finset (Fin N)) = switchCost N n r M := by
  unfold zeta localBudget switchCost
  rw [sum_powerset, card_univ, Fintype.card_fin]
  symm
  have he (k : ℕ) :
      ∑ S ∈ powersetCard k (univ : Finset (Fin N)),
        (if S.card ≤ n then (r/N)^S.card * M S.card else 0) =
      if k ≤ n then (N.choose k : ℝ) * (r/N)^k * M k else 0 := by
    have hu := sum_powersetCard k (univ : Finset (Fin N))
      (fun z => if z ≤ n then (r/N)^z * M z else 0)
    simpa [nsmul_eq_mul, mul_ite, mul_assoc] using hu
  simp_rw [he]
  rw [← sum_filter]
  congr 1
  ext i
  simp [mem_range]
  omega

lemma switchCost_limit (n : ℕ) (r : ℝ) (M : ℕ → ℝ) :
    Tendsto (fun N => switchCost N n r M) atTop (𝓝 (taylorCost n r M)) := by
  have hh : Tendsto (fun N : ℕ => (N:ℝ) * (r / N)) atTop (𝓝 r) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact (mul_div_cancel₀ _ (by positivity)).symm
  exact tendsto_finsetSum _ fun k _ =>
    (ProbabilityTheory.tendsto_choose_mul_pow_atTop k (p := fun N => r / N) hh).mul_const _

lemma tendsto_dilated (v : K → E) {f : E → ℝ} {r : ℝ} (hr : 0 < r)
    (m : Fin n → K) (hm : Function.Injective m) (hf : ContDiffAt ℝ n f x) :
    Tendsto (fun h => radius K h (univ.image m) *
      |coefficient (corners v f x (h*r)) (univ.image m)|) (𝓝[>] (0:ℝ))
      (𝓝 (r^n * |iteratedFDeriv ℝ n f x (v ∘ m)|)) := by
  have hu := tendsto_weighted (fun i => r • v i) m hm hf
  have hc (h) : corners (fun i => r • v i) f x h = corners v f x (h*r) := by
    funext S
    rw [corners, corners, ← smul_sum, mul_smul]
  have he : (fun i => r • v i) ∘ m = (fun j => r • (v ∘ m) j) := rfl
  simpa only [hc, he, ContinuousMultilinearMap.map_smul_univ, prod_const,
    card_univ, Fintype.card_fin, smul_eq_mul, abs_mul, abs_pow, abs_of_pos hr] using hu

private lemma tendsto_on (v : K → E) {f : E → ℝ} {r : ℝ} (hr : 0 < r)
    (S : Finset K) (hf : ContDiffAt ℝ S.card f x) :
    Tendsto (fun h => radius K h S * |coefficient (corners v f x (h*r)) S|)
      (𝓝[>] (0:ℝ)) (𝓝 (r^S.card * |iteratedFDeriv ℝ S.card f x (v ∘ enumeration S)|)) := by
  have he := tendsto_dilated v hr _ (enumeration_injective S) hf
  rw [image_enumeration] at he
  exact he

private theorem truncate_majorizes {v : K → E} {f : E → ℝ} {M : ℕ → ℝ} {r : ℝ}
    (hr : 0 < r) (hv : ∀ i, ‖v i‖ ≤ 1) (hf : ContDiffAt ℝ n f x)
    (hM : ∀ k : ℕ, k ≤ n → ‖iteratedFDeriv ℝ k f x‖ < M k) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Majorizes (radius K h)
      (truncate n (corners v f x (h*r))) (zeta (localBudget n r M)) := by
  apply eventually_all.mpr
  intro S
  by_cases hs : S.card ≤ n
  · have hh := tendsto_on v hr S (hf.of_le (by exact_mod_cast hs))
    have hb : |iteratedFDeriv ℝ S.card f x (v ∘ enumeration S)| < M S.card := by
      rw [← Real.norm_eq_abs]
      refine lt_of_le_of_lt ((iteratedFDeriv ℝ S.card f x).le_opNorm _) ?_
      refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ?_) (hM _ hs)
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hv _)
    filter_upwards [hh.eventually
      (gt_mem_nhds (mul_lt_mul_of_pos_left hb (pow_pos hr S.card)))] with h ht
    simpa only [truncate, coefficient_zeta, localBudget, hs, ite_true] using ht.le
  · exact Eventually.of_forall fun h => by simp [truncate, coefficient_zeta, localBudget, hs]

private theorem budget_of_switches {g : Finset K → ℝ} {f : E → ℝ} {r : ℝ}
    (hr : 0 < r) (hf : ContDiffAt ℝ n f x)
    (hg : ∀ v : K → E, (∀ i, ‖v i‖ ≤ 1) → ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ S : Finset K,
      S.card ≤ n → radius K h S * |coefficient (corners v f x (h*r)) S| ≤ coefficient g S)
    (h0 : ∀ S, 0 ≤ coefficient g S) (S : Finset K) :
    localBudget n r (fun k => ‖iteratedFDeriv ℝ k f x‖) S ≤ coefficient g S := by
  unfold localBudget
  split_ifs with hs
  · rw [← le_div_iff₀' (pow_pos hr _)]
    refine multilinear_unit (div_nonneg (h0 _) (by positivity)) fun u hu => ?_
    let v := fun i : K => if h : i ∈ S then u (S.equivFin ⟨i,h⟩) else 0
    have hv (i) : ‖v i‖ ≤ 1 := by
      unfold v
      split_ifs
      · exact hu _
      · simp
    have he : v ∘ enumeration S = u := by
      funext j
      simp [v, enumeration, (S.equivFin.symm j).property]
    rw [le_div_iff₀' (pow_pos hr _), ← he]
    exact le_of_tendsto (tendsto_on v hr S (hf.of_le (by exact_mod_cast hs)))
      ((hg v hv).mono fun _ ht => ht S hs)
  exact h0 S

omit [DecidableEq V] in
/-- A common comparison for all input switches bounds the full
factorially weighted sum of operator norms. The comparison can be
chosen separately for each switch count. -/
theorem taylorCost_of_envelope {R C : ℝ} {M : V → ℕ → ℝ} {ρ : V → ℝ}
    (Φ : (V → ℝ) → ℝ) (hR : 0 < R)
    (hf : ∀ i, ContDiffAt ℝ n (f i) x)
    (hs : ContDiffAt ℝ n (fun y => Φ (fun i => f i y)) x)
    (hM : ∀ i, ∀ k : ℕ, k ≤ n → ‖iteratedFDeriv ℝ k (f i) x‖ < M i k)
    (hρ : ∀ i, taylorCost n R (M i) < ρ i)
    (hmap : ∀ (N : ℕ) (r : V → Finset (Fin N) → ℝ),
      (∀ i T, 0 ≤ coefficient (r i) T) → (∀ i, r i univ ≤ ρ i) →
      ∃ g : Finset (Fin N) → ℝ, g univ ≤ C ∧
        ∀ (w : UnionWeight (Fin N)) (a : V → Finset (Fin N) → ℝ),
        (∀ i, Majorizes w (a i) (r i)) → Majorizes w (fun T => Φ (fun i => a i T)) g) :
    taylorCost n R (fun k => ‖iteratedFDeriv ℝ k (fun y => Φ (fun i => f i y)) x‖) ≤ C := by
  refine le_of_tendsto (switchCost_limit _ _ _) ?_
  have hlarge : ∀ᶠ N in atTop, ∀ i, switchCost N n R (M i) < ρ i :=
    eventually_all.mpr fun i => (switchCost_limit _ _ _).eventually (gt_mem_nhds (hρ i))
  filter_upwards [hlarge, eventually_ge_atTop n, eventually_gt_atTop 0] with N hN hnn hp
  let L : ℝ := R / N
  have hL : 0 < L := by unfold L; positivity
  let r (i : V) := zeta (localBudget n L (M i) (K := Fin N))
  have hr (i T) : 0 ≤ coefficient (r i) T := by
    unfold r
    rw [coefficient_zeta, localBudget]
    split_ifs with h
    · exact mul_nonneg (by positivity) ((norm_nonneg _).trans (hM _ _ h).le)
    exact le_rfl
  have hle (i) : r i univ ≤ ρ i :=
    (zeta_budget hnn R _).le.trans (hN i).le
  obtain ⟨g,hg,hmajor⟩ := hmap N r hr hle
  have hupper (v : Fin N → E) (hv : ∀ j, ‖v j‖ ≤ 1) :
      ∀ᶠ h : ℝ in 𝓝[>] 0, Majorizes (radius (Fin N) h)
        (fun T => Φ (fun i => truncate n (corners v (f i) x (h*L)) T)) g := by
    have hu := eventually_all.mpr fun i => truncate_majorizes hL hv (hf i) (hM i)
    exact hu.mono fun h hh => hmajor _ _ hh
  have hg0 : ∀ S, 0 ≤ coefficient g S := (hupper 0 (by simp)).exists.choose_spec.nonneg
  rw [← zeta_budget hnn]
  refine le_trans ?_ hg
  rw [← zeta_coefficient g univ]
  apply sum_le_sum
  intro T _
  refine budget_of_switches hL hs ?_ hg0 T
  intro v hv
  filter_upwards [hupper v hv] with h hh
  intro S hs'
  have he : coefficient (fun T => Φ (fun i => truncate n (corners v (f i) x (h*L)) T)) S =
      coefficient (corners v (fun y => Φ (fun i => f i y)) x (h*L)) S := by
    apply coefficient_eq_of_subset
    intro U hu
    simp only [truncate_eq ((card_le_card hu).trans hs'), corners]
  exact he ▸ hh S

omit [DecidableEq V] in
/-- Use a continuous comparison defined in a neighborhood of the
activity budget to include equality and vanishing activities. -/
theorem taylorSize_of_envelope {R : ℝ} {ρ : V → ℝ}
    (Φ Ψ : (V → ℝ) → ℝ) (hR : 0 < R)
    (hf : ∀ i, ContDiffAt ℝ n (f i) x) (hb : ∀ i, taylorSize n R (f i) x ≤ ρ i)
    (hs : ContDiffAt ℝ n (fun y => Φ (fun i => f i y)) x) (hΨ : ContinuousAt Ψ ρ)
    (hmap : ∀ᶠ u in 𝓝 ρ, ∀ (N : ℕ) (r : V → Finset (Fin N) → ℝ),
      (∀ i T, 0 ≤ coefficient (r i) T) → (∀ i, r i univ ≤ u i) →
      ∃ g : Finset (Fin N) → ℝ, g univ ≤ Ψ u ∧
        ∀ (w : UnionWeight (Fin N)) (a : V → Finset (Fin N) → ℝ),
        (∀ i, Majorizes w (a i) (r i)) → Majorizes w (fun T => Φ (fun i => a i T)) g) :
    taylorSize n R (fun y => Φ (fun i => f i y)) x ≤ Ψ ρ := by
  let d := taylorCost n R (fun _ => 1) + 1
  let r (t : ℝ) (i : V) := ρ i + t * d
  have hr : Tendsto r (𝓝[>] 0) (𝓝 ρ) := by
    have hu : Continuous r := by unfold r; fun_prop
    simpa [r] using hu.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  refine ge_of_tendsto (hΨ.tendsto.comp hr) ?_
  filter_upwards [hr.eventually hmap, self_mem_nhdsWithin] with t ht ht'
  have ht0 : 0 < t := ht'
  refine taylorCost_of_envelope (n := n) (ρ := r t)
    (M := fun i k => ‖iteratedFDeriv ℝ k (f i) x‖ + t) Φ hR hf hs
    (fun _ _ _ => lt_add_of_pos_right _ ht0) (fun i => ?_) ht
  rw [taylorCost_add_const]
  exact add_lt_add_of_le_of_lt (hb i) (mul_lt_mul_of_pos_left
    (lt_add_of_pos_right _ zero_lt_one) ht0)

end SubsetExpansion

/-- Kotecký–Preiss control of the signed regular logarithm in the real
Taylor norm. No extra source radius or derivative is used. -/
theorem regularLog_taylorSize {R : ℝ} {a ρ : V → ℝ} (hR : 0 < R)
    (hf : ∀ i, ContDiffAt ℝ n (f i) x) (hb : ∀ i, taylorSize n R (f i) x ≤ ρ i)
    (hkp : KoteckyPreissCondition (plaquetteGraph supp) (fun i => ((-ρ i : ℝ) : ℂ)) a)
    (S : Finset V) :
    ContDiffAt ℝ n (fun y => regularLog supp (fun i => f i y) S) x ∧
    taylorSize n R (fun y => regularLog supp (fun i => f i y) S) x ≤
      |regularLog supp (-ρ) S| := by
  obtain ⟨c,hc⟩ := hkp.dobrushin_nhds
  have hpos := partitionFunction_pos_of_dobrushin hc.self_of_nhds
  have ha (i) : |f i x| ≤ ρ i := by
    rw [← Real.norm_eq_abs]
    exact (value_le_taylorSize hR.le _ _ _).trans (hb i)
  have hs := smooth_regularLog supp hf
    (partitionFunction_pos_of_dobrushin (hc.self_of_nhds.mono_activity fun i => by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg
        ((abs_nonneg _).trans (ha i))] using ha i)) S
  refine ⟨hs, ?_⟩
  refine taylorSize_of_envelope (fun w => regularLog supp w S)
    (fun u => |regularLog supp (-u) S|) hR hf hb hs ?_ ?_
  · have hcont (i : V) : ContDiffAt ℝ (0 : ℕ) (fun u : V → ℝ => -u i) ρ :=
      ((ContinuousLinearMap.proj i : (V → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt).neg
    have hu := smooth_regularLog (n := 0) (x := ρ)
      (f := fun i (u : V → ℝ) => -u i) supp hcont hpos S
    simpa only [Pi.neg_def] using hu.continuousAt.abs
  · have hi : Continuous (fun u : V → ℝ => fun i => ((-u i : ℝ) : ℂ)) := by fun_prop
    filter_upwards [(hi.continuousAt (x := ρ)).eventually hc] with u hu
    exact fun N r hr hr' => source_log_envelope _ r hr hr' hu univ S

/-- The order-independent comparison controls a convergent sum of
operator norms with an explicit spatial budget. The input bounds here
are required for every order. A bound at a single point alone says
nothing about Taylor reconstruction away from that point. -/
theorem regularLog_all_orders (W : UnionWeight V) {R : ℝ} {a ρ : V → ℝ} {δ : ℝ}
    (hne : ∀ i, (supp i).Nonempty) (hR : 0 < R)
    (hδ : 0 ≤ δ) (hit : ∀ z, ∑ i : V with z ∈ supp i, W {i} * ρ i * Real.exp (a i) ≤ δ)
    (hsize : ∀ i, (supp i).card * δ ≤ a i)
    (hf : ∀ i, ∀ n : ℕ, ContDiffAt ℝ n (f i) x)
    (hb : ∀ i n, taylorSize n R (f i) x ≤ ρ i) :
    (∀ z, ∑ S ∈ connectedPlaquettes supp with z ∈ plaquetteSupport supp S,
      W S * |regularLog supp (-ρ) S| ≤ δ) ∧
    ∀ S, let F := fun y => regularLog supp (fun i => f i y) S
         (∀ n : ℕ, ContDiffAt ℝ n F x) ∧
         Summable (fun k : ℕ => R^k / k.factorial * ‖iteratedFDeriv ℝ k F x‖) ∧
         ∑' k : ℕ, R^k / k.factorial * ‖iteratedFDeriv ℝ k F x‖ ≤
           |regularLog supp (-ρ) S| := by
  have hρ (i) := (norm_nonneg _).trans ((value_le_taylorSize hR.le _ _ _).trans (hb i 0))
  have hk := kp_of_weighted_hits supp W hne hρ hδ hit hsize
  refine ⟨(regularLog_hit supp (-ρ) W hne hδ (a := a)
    (by simpa only [Pi.neg_apply, abs_neg, abs_of_nonneg (hρ _)] using hit) hsize).2,
    fun S => ?_⟩
  let F := fun y => regularLog supp (fun i => f i y) S
  have hout (n : ℕ) := regularLog_taylorSize supp hR
    (fun i => hf i n) (fun i => hb i n) hk S
  have hh (n : ℕ) : ∑ k ∈ range n, R^k / k.factorial * ‖iteratedFDeriv ℝ k F x‖ ≤
      |regularLog supp (-ρ) S| := by
    cases n with
    | zero => simp
    | succ n => exact (hout n).2
  exact ⟨fun n => (hout n).1, summable_of_sum_range_le (fun _ => by positivity) hh,
    Real.tsum_le_of_sum_range_le (fun _ => by positivity) hh⟩

/-- Uniform input bounds throughout the source ball give reconstruction
with an error summable over all spatial labels at a site. -/
theorem regularLog_series (W : UnionWeight V) {R : ℝ} {a ρ : V → ℝ} {δ : ℝ}
    (hne : ∀ i, (supp i).Nonempty) (hR : 0 < R)
    (hδ : 0 ≤ δ) (hit : ∀ z, ∑ i : V with z ∈ supp i, W {i} * ρ i * Real.exp (a i) ≤ δ)
    (hsize : ∀ i, (supp i).card * δ ≤ a i)
    (hf : ∀ y ∈ Metric.ball x R, ∀ i, ∀ n : ℕ, ContDiffAt ℝ n (f i) y)
    (hb : ∀ y ∈ Metric.ball x R, ∀ i n, taylorSize n R (f i) y ≤ ρ i) :
    let F := fun S y => regularLog supp (fun i => f i y) S
    (∀ S, HasFPowerSeriesOnBall (F S) (taylorSeries (F S) x) x (ENNReal.ofReal R)) ∧
    ∀ z (y : E), ‖y‖ < R → ∀ n : ℕ,
      ∑ S ∈ connectedPlaquettes supp with z ∈ plaquetteSupport supp S,
        W S * ‖F S (x + y) - ∑ k ∈ range (n+1), taylorSeries (F S) x k (fun _ => y)‖ ≤
      δ * (‖y‖ / R)^(n+1) := by
  let F := fun S y => regularLog supp (fun i => f i y) S
  have hx := Metric.mem_ball_self (x := x) hR
  have hρ (i) := (norm_nonneg _).trans ((value_le_taylorSize hR.le _ _ _).trans (hb x hx i 0))
  have hk := kp_of_weighted_hits supp W hne hρ hδ hit hsize
  have hu (S) (y) (hy : y ∈ Metric.ball x R) (n : ℕ) :=
    regularLog_taylorSize supp hR (fun i => hf y hy i n) (fun i => hb y hy i n) hk S
  refine ⟨fun S => hasFPowerSeriesOnBall_of_taylorSize hR
    (fun y hy n => (hu S y hy n).1) (fun y hy n => (hu S y hy n).2), ?_⟩
  intro z y hy n
  have hsum := (regularLog_hit supp (-ρ) W hne hδ (a := a)
    (by simpa only [Pi.neg_apply, abs_neg, abs_of_nonneg (hρ _)] using hit) hsize).2 z
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro S _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (W.one_le S))
  have ht (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : x + t • y ∈ Metric.ball x R := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hy
  exact geometric_remainder hR
    (fun t h => by simpa using (hu S _ (ht t h) (n+1)).1)
    (fun t h => (term_le_taylorSize hR.le le_rfl _ _).trans (hu S _ (ht t h) (n+1)).2)

end Mettapedia.Combinatorics.PolymerGas
