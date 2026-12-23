import Mettapedia.Combinatorics.PolymerGas.CoverSource
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Real source derivatives of regular log coefficients

A mixed difference quotient is an ordinary directional tensor evaluated
at a nearby point. This relates weighted finite switches to derivatives
of the logarithm on real neighborhoods.
-/

noncomputable section
set_option autoImplicit false

open Filter Finset Topology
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
  let m (j : Fin S.card) := (S.equivFin.symm j).val
  have hm : Function.Injective m := Subtype.val_injective.comp S.equivFin.symm.injective
  have hi : univ.image m = S := by
    ext i
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact (S.equivFin.symm j).2
    exact mem_image.mpr ⟨S.equivFin ⟨i,h⟩, mem_univ _, by simp [m]⟩
  have hh := tendsto_weighted v m hm (hf.of_le (by exact_mod_cast S.card_le_univ))
  rw [hi] at hh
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
    exact prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hv _)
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

end Mettapedia.Combinatorics.PolymerGas
