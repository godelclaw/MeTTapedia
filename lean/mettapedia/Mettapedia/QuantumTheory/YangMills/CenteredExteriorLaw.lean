import Mettapedia.QuantumTheory.YangMills.CenteredExterior
import Mettapedia.QuantumTheory.YangMills.CenteredTileSource

/-!
# Exact exterior marginals of centered Wilson kernels

A site set on the outgoing torus contains the cell projections of all
removed input vertices. At any fixed exterior, every internal output
density integrates to one even when its mean vanishes. The exterior
marginal therefore evolves by itself, also with a mark comparing the
incoming and outgoing exteriors.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior

open CenteredConnectors CenteredWords
open SU2WilsonBlockPilot (SU2)
open WilsonPinnedIntegral (pin average)
open WilsonBlockElimination (marginal)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open SU2WilsonAveragedKernel (rho integral_rho continuous_rho rho_pos)

abbrev Config (n : Axis → ℕ) := Field (Box n) SU2
abbrev Pair (k : ℕ) (n : Axis → ℕ) := Config n × Config (dilate k n)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k : ℕ}

def kept (P : Set (Box n)) : Finset (Box n × Axis) :=
  univ.filter (fun l => ¬touches P l)

@[simp] theorem mem_kept {P : Set (Box n)} {l : Box n × Axis} :
    l ∈ kept P ↔ ¬touches P l := by simp [kept]

def mass (P : Set (Box n)) (W : C(Config n, ℝ)) : C(Config n, ℝ) :=
  average volume (kept P) W

theorem mass_apply (P : Set (Box n)) (W : C(Config n, ℝ)) (v : Config n) :
    mass P W v = ∫ V : Config n, W (pin (kept P) v V) := by
  rw [volume_pi]
  rfl

theorem mass_pos {W : C(Config n, ℝ)} (hw : ∀ U, 0 < W U) (P : Set (Box n)) :
    ∀ v, 0 < mass P W v :=
  WilsonPinnedIntegral.average_pos _ _ _ hw

theorem mass_mono (P : Set (Box n)) {W W' : C(Config n, ℝ)} (h : ∀ U, W U ≤ W' U) :
    ∀ v, mass P W v ≤ mass P W' v := by
  intro v
  have hc : Continuous (pin (kept P) v : Config n → Config n) :=
    (WilsonPinnedIntegral.pinMap (kept P)).continuous.comp (continuous_const.prodMk continuous_id)
  rw [mass_apply,mass_apply]
  exact integral_mono (integrable_continuous_fun _ (W.continuous.comp hc))
    (integrable_continuous_fun _ (W'.continuous.comp hc)) (fun _ => h _)

theorem integral_mass (P : Set (Box n)) (W : C(Config n, ℝ)) :
    (∫ U, mass P W U) = ∫ U, W U := by
  rw [volume_pi]
  exact WilsonPinnedIntegral.integral_average _ _ W

omit [∀ i, NeZero (n i)] in
@[fun_prop] theorem continuous_center (k : ℕ) (n : Axis → ℕ) (l : Box n × Axis) :
    Continuous (fun U : Config (dilate k n) => (rectangle k n).center U l) :=
  continuous_mean _ _ _ _

omit [∀ i, NeZero (n i)] in
def restricted (k : ℕ) (n : Axis → ℕ) (s : Box n × Axis → ℝ)
    (L : Finset (Box n × Axis)) : C(Pair k n, ℝ) :=
  ⟨fun p => ∏ l ∈ L, rho (s l) ((rectangle k n).center p.2 l) (p.1 l), by
    apply continuous_finsetProd
    intro l _
    have hp : Continuous (fun p : Pair k n => ((s l, (rectangle k n).center p.2 l), p.1 l)) :=
      (continuous_const.prodMk ((continuous_center k n l).comp continuous_snd)).prodMk
        ((continuous_apply l).comp continuous_fst)
    have h := continuous_rho.comp hp
    exact h⟩

theorem integrate_subset (s : Box n × Axis → ℝ) (S : Finset (Box n × Axis)) (U : Config (dilate k n))
    (v : Config n) :
    (∫ V, restricted k n s univ (pin S v V, U)) =
      restricted k n s S (v,U) := by
  let f (l : Box n × Axis) (w : SU2) :=
    rho (s l) ((rectangle k n).center U l) (if l ∈ S then v l else w)
  change (∫ V : Config n, ∏ l, f l (V l)) = _
  rw [volume_pi, integral_fintype_prod_eq_prod (μ := fun _ => (volume : Measure SU2))]
  refine (Finset.prod_subset (subset_univ S)
    (f := fun i => ∫ w, f i w) ?_).symm.trans ?_
  · intro l _ hl
    simp only [f,ite_eq_right hl,integral_rho]
  · exact prod_congr rfl fun l hl => by simp [f, hl]

theorem integrate_links (s : Box n × Axis → ℝ) (P : Set (Box n)) (U : Config (dilate k n))
    (v : Config n) :
    (∫ V, restricted k n s univ (pin (kept P) v V, U)) =
      restricted k n s (kept P) (v,U) :=
  integrate_subset s (kept P) U v

omit [∀ i, NeZero (n i)] in
def Local (O : Set (Box (dilate k n))) (P : Set (Box n)) (A : C(Pair k n, ℝ)) : Prop :=
  ∀ v v' U U', Agree P v v' → Agree O U U' → A (v,U) = A (v',U')

theorem restrict_local {O : Set (Box (dilate k n))} {P : Set (Box n)}
    (hp : Set.MapsTo (parent k n) O P) (s : Box n × Axis → ℝ) :
    Local O P (restricted k n s (kept P)) := by
  intro v v' U U' hv hu
  refine prod_congr rfl fun l hl => ?_
  change rho (s l) ((rectangle k n).center U l) (v l) =
    rho (s l) ((rectangle k n).center U' l) (v' l)
  rw [hv l (mem_kept.mp hl),center_eq hp hu (mem_kept.mp hl)]

def update (s : Box n × Axis → ℝ) (A : C(Pair k n, ℝ))
    (W : C(Config (dilate k n), ℝ)) : C(Config n, ℝ) :=
  marginal volume (WilsonKernelTransport.fineMark W * A * restricted k n s univ)

theorem update_apply (s : Box n × Axis → ℝ) (A : C(Pair k n, ℝ))
    (W : C(Config (dilate k n), ℝ)) (V : Config n) :
    update s A W V = ∫ U, W U * A (V,U) * restricted k n s univ (V,U) := rfl

theorem update_one (s : ℝ) (W : C(Config (dilate k n), ℝ)) :
    update (fun _ => s) 1 W = (rectangle k n).output s W := by
  unfold update
  rw [mul_one]
  rfl

variable {O : Set (Box (dilate k n))} {P : Set (Box n)} {A : C(Pair k n, ℝ)}

theorem pin_agree (P : Set (Box n)) (v V : Config n) : Agree P (pin (kept P) v V) v := by
  intro l hl
  simp [pin, hl]

theorem average_update (S : Finset (Box n × Axis)) (s : Box n × Axis → ℝ)
    (W : C(Config (dilate k n), ℝ)) (v : Config n)
    (hA : ∀ V U, (∀ l ∈ S, V l = v l) → A (V,U) = A (v,U)) :
    average volume S (update s A W) v =
      ∫ U, W U * A (v,U) * restricted k n s S (v,U) := by
  let R := restricted k n s univ
  let p : Config n → Config n := pin S v
  have hc : Continuous p :=
    (WilsonPinnedIntegral.pinMap S).continuous.comp (continuous_const.prodMk continuous_id)
  have he (V : Config n) (U : Config (dilate k n)) :
      A (p V,U) = A (v,U) := hA _ _ (fun l hl => by simp [p,pin,hl])
  have hv : average volume S (update s A W) v = ∫ V, update s A W (pin S v V) := by
    rw [volume_pi]
    rfl
  rw [hv]
  change (∫ V, ∫ U, W U * A (p V,U) * R (p V,U)) = _
  simp_rw [he]
  have hi : Continuous (fun z : Config n × Config (dilate k n) =>
      W z.2 * A (v,z.2) * R (p z.1,z.2)) :=
    ((W.continuous.comp continuous_snd).mul (A.continuous.comp
      (continuous_const.prodMk continuous_snd))).mul
        (R.continuous.comp ((hc.comp continuous_fst).prodMk continuous_snd))
  rw [integral_integral_swap (integrable_continuous_fun _ hi)]
  simp_rw [integral_const_mul]
  simp_rw [p,R,integrate_subset]

theorem mass_update (s : Box n × Axis → ℝ) (W : C(Config (dilate k n), ℝ))
    (hA : Local O P A) (v : Config n) :
    mass P (update s A W) v =
      ∫ U, W U * A (v,U) * restricted k n s (kept P) (v,U) :=
  average_update _ s W v (fun V U he =>
    hA V v U U (fun l hl => he l (mem_kept.mpr hl)) (fun _ _ => rfl))

private theorem collapse (P : Set (Box n)) (W F : C(Config n, ℝ))
    (hf : ∀ U V, Agree P U V → F U = F V) :
    (∫ U, W U * F U) = ∫ U, mass P W U * F U := by
  change (∫ U, (W * F) U) = _
  rw [← integral_mass P (W*F),mass,WilsonPinnedIntegral.average_mul_of_local]
  · rfl
  · intro U V he
    exact hf _ _ (fun l hl => he l (mem_kept.mpr hl))

/-- The measured exterior has no dependence on the precision inside.
The right side only needs the exterior marginal of the input. -/
theorem exterior_law (hp : Set.MapsTo (parent k n) O P)
    {s t : Box n × Axis → ℝ} (hs : ∀ l ∈ kept P, s l = t l)
    (W : C(Config (dilate k n), ℝ)) (hA : Local O P A) (v : Config n) :
    mass P (update s A W) v =
      ∫ U, mass O W U * A (v,U) * restricted k n t (kept P) (v,U) := by
  rw [mass_update s W hA]
  have he (U : Config (dilate k n)) :
      restricted k n s (kept P) (v,U) = restricted k n t (kept P) (v,U) :=
    prod_congr rfl fun l hl => by rw [hs l hl]
  simp_rw [he,mul_assoc]
  let F : C(Config (dilate k n), ℝ) :=
    ⟨fun U => A (v,U) * restricted k n t (kept P) (v,U), by fun_prop⟩
  apply collapse O W F
  intro U V huv
  exact congrArg₂ (· * ·) (hA v v U V (fun _ _ => rfl) huv)
    (restrict_local hp t v v U V (fun _ _ => rfl) huv)

theorem compare (hp : Set.MapsTo (parent k n) O P)
    {s t : Box n × Axis → ℝ} (hs : ∀ l ∈ kept P, s l = t l)
    {W W' : C(Config (dilate k n), ℝ)} (hw : ∀ U, mass O W U ≤ mass O W' U)
    (hA : Local O P A) (ha : ∀ p, 0 ≤ A p) (v : Config n) :
    mass P (update s A W) v ≤ mass P (update t A W') v := by
  rw [exterior_law hp hs W hA,exterior_law hp (t := t) (fun _ _ => rfl) W' hA]
  apply integral_mono (integrable_continuous_fun _ (by fun_prop))
    (integrable_continuous_fun _ (by fun_prop))
  intro U
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw U) (ha _))
    (prod_nonneg fun _ _ => (rho_pos _ _ _).le)

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior
