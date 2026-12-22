import Mettapedia.QuantumTheory.YangMills.CenteredExteriorLaw

/-!
# Discrepancy control conditional on the terminal exterior

At each step retain a positive part of the density, supported on
outputs reachable using small discrepancies inside the removed region.
Its relative mass lower bound holds separately on every exterior
slice. The retained part is continuous even though no measurability
of the set of reachable configurations is needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior

open CenteredConnectors
open WilsonPinnedIntegral (pin)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open SU2WilsonAveragedKernel (rho_pos)
open CenteredTileBound.Exchange (forward)
open SU2WilsonForwardNoise (square History)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k : ℕ}

theorem mass_smul (P : Set (Box n)) (c : ℝ) (W : C(Config n, ℝ)) (v : Config n) :
    mass P (c • W) v = c * mass P W v := by
  simp only [mass_apply,ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul]

theorem mass_sub (P : Set (Box n)) (W Y : C(Config n, ℝ)) (v : Config n) :
    mass P (W-Y) v = mass P W v - mass P Y v := by
  have hc : Continuous (pin (kept P) v : Config n → Config n) :=
    (WilsonPinnedIntegral.pinMap (kept P)).continuous.comp (continuous_const.prodMk continuous_id)
  simp only [mass_apply,ContinuousMap.sub_apply]
  exact integral_sub (integrable_continuous_fun _ (W.continuous.comp hc))
    (integrable_continuous_fun _ (Y.continuous.comp hc))

theorem mass_sum {ι : Type*} (P : Set (Box n)) (S : Finset ι) (W : ι → C(Config n, ℝ))
    (v : Config n) : mass P (∑ i ∈ S, W i) v = ∑ i ∈ S, mass P (W i) v := by
  have hc : Continuous (pin (kept P) v : Config n → Config n) :=
    (WilsonPinnedIntegral.pinMap (kept P)).continuous.comp (continuous_const.prodMk continuous_id)
  simp only [mass_apply,ContinuousMap.sum_apply]
  exact integral_finsetSum S fun i _ =>
    integrable_continuous_fun _ ((W i).continuous.comp hc)

variable {O : Set (Box (dilate k n))} {P : Set (Box n)} {A : C(Pair k n, ℝ)}
    {W G : C(Config (dilate k n), ℝ)} {s t : ℝ}

theorem update_nn (u : Box n × Axis → ℝ) (ha : ∀ p, 0 ≤ A p) (hw : ∀ U, 0 ≤ W U)
    (v : Config n) : 0 ≤ update u A W v :=
  integral_nonneg fun U => mul_nonneg (mul_nonneg (hw U) (ha _))
    (prod_nonneg fun _ _ => (rho_pos _ _ _).le)

theorem update_smul (u : Box n × Axis → ℝ) (A : C(Pair k n, ℝ)) (c : ℝ)
    (W : C(Config (dilate k n), ℝ)) : update u A (c • W) = c • update u A W := by
  ext1 v
  simp only [update_apply,ContinuousMap.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

theorem update_mono (u : Box n × Axis → ℝ) (ha : ∀ p, 0 ≤ A p)
    (hw : ∀ U, G U ≤ W U) (v : Config n) : update u A G v ≤ update u A W v := by
  rw [update_apply,update_apply]
  apply integral_mono (integrable_continuous_fun _ (by fun_prop))
    (integrable_continuous_fun _ (by fun_prop))
  intro U
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw U) (ha _))
    (prod_nonneg fun _ _ => (rho_pos _ _ _).le)

def toll (s t : ℝ) := Real.exp (3/2 * Real.log 2 - s/4*t^2)

def lower (s : ℝ) (l i : Box n × Axis) : ℝ := (if i ∈ ({l} : Finset _) then 1/2 else 1) * s

def safe (k : ℕ) (D : Finset (Box n × Axis)) (t : ℝ) (V : Config n)
    (U : Config (dilate k n)) :=
  ∀ l ∈ D, square ((rectangle k n).center U l) (V l) ≤ t^2

theorem single (hs : 0 ≤ s) (V : Config n) (U : Config (dilate k n))
    (l : Box n × Axis) (h : t^2 < square ((rectangle k n).center U l) (V l)) :
    restricted k n (fun _ => s) univ (V,U) ≤ toll s t * restricted k n (lower s l) univ (V,U) := by
  let H := forward k n U hs
  have hh : s/4*t^2 - 3/2 * Real.log 2 ≤ (H.half {l}).score V := by
    rw [History.half_score]
    simp only [History.cost,card_singleton,sum_singleton,Nat.cast_one,one_mul]
    exact sub_le_sub (mul_le_mul_of_nonneg_left h.le (by positivity)) le_rfl
  have hr := (H.half {l}).pointwise hh
  rw [neg_sub] at hr
  have he : (H.half {l}).reduced.density V = restricted k n (lower s l) univ (V,U) := by
    refine prod_congr rfl fun i _ => ?_
    have ht : (H.half {l}).reduced.precision i V = lower s l i := by
      by_cases hi : i = l <;>
        simp [History.Scale.reduced, History.half, lower, H, forward, hi]
    rw [History.factor,ht]
    rfl
  rw [he] at hr
  exact hr

def takeStep (s t : ℝ) (D : Finset (Box n × Axis)) (A : C(Pair k n, ℝ))
    (G : C(Config (dilate k n), ℝ)) : C(Config n, ℝ) :=
  (update (fun _ => s) A G - toll s t • ∑ l ∈ D, update (lower s l) A G) ⊔ 0

theorem takeStep_bounds (s t : ℝ) (D : Finset (Box n × Axis)) (ha : ∀ p, 0 ≤ A p)
    (hg : ∀ U, 0 ≤ G U) (v : Config n) :
    0 ≤ takeStep s t D A G v ∧ takeStep s t D A G v ≤ update (fun _ => s) A G v := by
  have hn := sum_nonneg (s := D) (f := fun l => update (lower s l) A G v)
    (fun l _ => update_nn _ ha hg _)
  have hc : 0 ≤ toll s t := (Real.exp_pos _).le
  simp only [takeStep,ContinuousMap.sup_apply,ContinuousMap.sub_apply,
    ContinuousMap.smul_apply,ContinuousMap.sum_apply,ContinuousMap.zero_apply,smul_eq_mul]
  exact ⟨le_sup_right, sup_le (sub_le_self _ (mul_nonneg hc hn)) (update_nn _ ha hg _)⟩

theorem precursor (hs : 0 ≤ s) (ha : ∀ p, 0 ≤ A p) (hg : ∀ U, 0 ≤ G U)
    {D : Finset (Box n × Axis)} {v : Config n} (h : 0 < takeStep s t D A G v) :
    ∃ U, 0 < G U ∧ 0 < A (v,U) ∧ safe k D t v U := by
  by_contra hn
  let f (u : Box n × Axis → ℝ) (U : Config (dilate k n)) :=
    G U * A (v,U) * restricted k n u univ (v,U)
  have hc (u) : Integrable (f u) volume :=
    integrable_continuous_fun _ (by unfold f; fun_prop)
  have hf (l U) : 0 ≤ f (lower s l) U :=
    mul_nonneg (mul_nonneg (hg U) (ha _)) (prod_nonneg fun _ _ => (rho_pos _ _ _).le)
  have hu (U) : f (fun _ => s) U ≤ toll s t * ∑ l ∈ D, f (lower s l) U := by
    rcases (mul_nonneg (hg U) (ha (v,U))).eq_or_lt with hz | hp
    · simp [f,← hz]
    have hm : ¬ safe k D t v U :=
      fun hh => hn ⟨U, pos_of_mul_pos_left hp (ha _), pos_of_mul_pos_right hp (hg U), hh⟩
    unfold safe at hm
    push Not at hm
    obtain ⟨l,hl,hh⟩ := hm
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun i => f (lower s i) U) (fun i _ => hf i _) hl)
      (show 0 ≤ toll s t from (Real.exp_pos _).le))
    unfold f
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (single hs v U l hh) hp.le
  have he := integral_mono (hc (fun _ => s))
    ((integrable_finsetSum D (fun l _ => hc (lower s l))).const_mul (toll s t)) hu
  rw [integral_const_mul,integral_finsetSum D (fun l _ => hc (lower s l))] at he
  apply h.not_ge
  simp only [takeStep,ContinuousMap.sup_apply,ContinuousMap.sub_apply,
    ContinuousMap.smul_apply,ContinuousMap.sum_apply,ContinuousMap.zero_apply,smul_eq_mul]
  exact sup_le (sub_nonpos.mpr he) le_rfl

def fraction (s t : ℝ) (D : Finset (Box n × Axis)) :=
  max 0 (1 - toll s t * D.card)

theorem takeStep_mass (hp : Set.MapsTo (parent k n) O P)
    (s t : ℝ) (D : Finset (Box n × Axis)) (hd : ∀ l ∈ D, touches P l)
    (hA : Local O P A) (ha : ∀ p, 0 ≤ A p) (hg : ∀ U, 0 ≤ G U) (v : Config n) :
    fraction s t D * mass P (update (fun _ => s) A G) v ≤ mass P (takeStep s t D A G) v := by
  have hm (l) (hl : l ∈ D) :
      mass P (update (lower s l) A G) v = mass P (update (fun _ => s) A G) v := by
    have hh (i : Box n × Axis) (hi : i ∈ kept P) : lower s l i = s := by
      have hne : i ≠ l := fun he => mem_kept.mp hi (he.symm ▸ hd l hl)
      simp [lower,hne]
    rw [exterior_law hp (t := fun _ => s) hh G hA,
        exterior_law hp (t := fun _ => s) (fun _ _ => rfl) G hA]
  have hw : 0 ≤ mass P (update (fun _ => s) A G) v := by
    rw [mass_apply]
    exact integral_nonneg fun _ => update_nn _ ha hg _
  unfold fraction
  rw [max_mul_of_nonneg _ _ hw, zero_mul]
  refine max_le ?_ ?_
  · rw [mass_apply]
    exact integral_nonneg fun _ => (takeStep_bounds s t D ha hg _).1
  let B := update (fun _ => s) A G - toll s t • ∑ l ∈ D, update (lower s l) A G
  refine le_trans ?_ (mass_mono P (W := B) (fun _ => le_sup_left) v)
  unfold B
  rw [mass_sub,mass_smul,mass_sum,sum_congr rfl hm,sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- A common fraction of the full mass can be kept on each exterior
slice while requiring the density to vanish outside a reachable set. -/
def Reaches (P : Set (Box n)) (W : C(Config n, ℝ)) (S : Set (Config n)) (p : ℝ) : Prop :=
  ∃ G : C(Config n, ℝ), (∀ v, 0 ≤ G v ∧ G v ≤ W v) ∧
    (∀ v, 0 < G v → v ∈ S) ∧ ∀ v, p * mass P W v ≤ mass P G v

theorem start {W : C(Config n, ℝ)} (hw : ∀ U, 0 ≤ W U)
    (P : Set (Box n)) {S : Set (Config n)} (hs : ∀ U, 0 < W U → U ∈ S) :
    Reaches P W S 1 :=
  ⟨W,fun U => ⟨hw U,le_rfl⟩,hs,fun v => by rw [one_mul]⟩

theorem Reaches.next {S : Set (Config (dilate k n))} {S' : Set (Config n)} {p : ℝ}
    (h : Reaches O W S p) (hp : Set.MapsTo (parent k n) O P)
    (hA : Local O P A) (ha : ∀ z, 0 ≤ A z) (hs : 0 ≤ s)
    {D : Finset (Box n × Axis)} (hd : ∀ l ∈ D, touches P l)
    (hstep : ∀ U ∈ S, ∀ v, 0 < A (v,U) → safe k D t v U → v ∈ S') :
    Reaches P (update (fun _ => s) A W) S' (fraction s t D * p) := by
  obtain ⟨G,hg,hsupp,hm⟩ := h
  have hn := fun U => (hg U).1
  refine ⟨takeStep s t D A G, fun v =>
    ⟨(takeStep_bounds s t D ha hn v).1, (takeStep_bounds s t D ha hn v).2.trans
      (update_mono _ ha (fun U => (hg U).2) v)⟩, ?_, ?_⟩
  · intro v hv
    obtain ⟨U,hu,hc,ht⟩ := precursor hs ha hn hv
    exact hstep U (hsupp U hu) v hc ht
  · intro v
    rw [mul_assoc]
    refine le_trans ?_ (takeStep_mass hp s t D hd hA ha hn v)
    apply mul_le_mul_of_nonneg_left _ (le_max_left _ _)
    have hh : ∀ U, mass O (p • W) U ≤ mass O G U :=
      fun U => by rw [mass_smul]; exact hm U
    have he := compare hp (s := fun _ => s) (t := fun _ => s) (fun _ _ => rfl) hh hA ha v
    rwa [update_smul,mass_smul] at he

def event (P : Set (Box n)) (W : C(Config n, ℝ)) (F : Set (Config n)) (v : Config n) :=
  ∫ V : Config n in (pin (kept P) v) ⁻¹' F, W (pin (kept P) v V)

theorem event_le {W : C(Config n, ℝ)} (hw : ∀ U, 0 ≤ W U) (P : Set (Box n))
    (F : Set (Config n)) (v : Config n) : event P W F v ≤ mass P W v := by
  have hc : Continuous (pin (kept P) v : Config n → Config n) :=
    (WilsonPinnedIntegral.pinMap (kept P)).continuous.comp (continuous_const.prodMk continuous_id)
  rw [mass_apply]
  exact setIntegral_le_integral (integrable_continuous_fun _ (W.continuous.comp hc))
    (ae_of_all _ fun _ => hw _)

theorem Reaches.miss {S : Set (Config n)} {p : ℝ} {W : C(Config n, ℝ)}
    (h : Reaches P W S p) {F : Set (Config n)} (hfm : MeasurableSet F) (hf : Disjoint S F) (v : Config n) :
    event P W F v ≤ (1-p) * mass P W v := by
  obtain ⟨G,hg,hsupp,hm⟩ := h
  have he : event P W F v = event P (W-G) F v := by
    have hc : Continuous (pin (kept P) v : Config n → Config n) :=
      (WilsonPinnedIntegral.pinMap (kept P)).continuous.comp (continuous_const.prodMk continuous_id)
    apply setIntegral_congr_fun (hfm.preimage hc.measurable)
    intro u hu
    have hh := (hg (pin (kept P) v u)).1
    have hw : G (pin (kept P) v u) ≤ 0 :=
      le_of_not_gt fun h' => Set.disjoint_left.mp hf (hsupp _ h') hu
    simp only [ContinuousMap.sub_apply, hw.antisymm hh, sub_zero]
  rw [he]
  refine le_trans (event_le (W := W-G) (fun u => sub_nonneg.mpr (hg u).2) P F v) ?_
  rw [mass_sub, sub_mul, one_mul]
  exact sub_le_sub_left (hm v) _

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior
