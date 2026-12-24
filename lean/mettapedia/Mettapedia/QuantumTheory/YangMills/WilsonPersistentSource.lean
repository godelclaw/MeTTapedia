import Mettapedia.QuantumTheory.YangMills.SU2WilsonSignedPaths
import Mettapedia.QuantumTheory.YangMills.WilsonPersistentDefect
import Mettapedia.QuantumTheory.YangMills.WilsonPathDispersion

/-!
# A persistent change of variables for the sixteen-path kernel

Translate the original field and the retained field by a central sign on
one link each. Only eight kernel factors can change. Their log likelihood
ratios are controlled by nearby plaquettes of the original field. The
sum of the local tests before and after the translation is bounded below
on every configuration, including the zero set of the block means.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonPersistentSource

open StrongCouplingCrossing WilsonDyadicGeometry MaxwellAveragedBlock
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonBlockIntegration
open SU2WilsonAveragedBlock SU2WilsonAveragedPaths SU2WilsonAveragedKernel
open SU2WilsonAveragedCenter SU2WilsonSignedPaths SU2WilsonAssembly.ScaleTwo
open WilsonPersistentDefect
open WilsonPathDispersion (near dispersion_local)

variable {n : ℕ}

def shift (n : ℕ) (l : Link 4 n) : Subgroup.center SU2 :=
  ⟨flip n l, by unfold WilsonPersistentDefect.flip; split; exact minusOne_mem_center; exact Subgroup.one_mem _⟩

private def binary (u : SU2) := u = 1 ∨ u = minusOne

private lemma binary_mul {u v : SU2} (hu : binary u) (hv : binary v) : binary (u*v) := by
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp [binary, minusOne_mul_self]

private lemma binary_inv {u : SU2} (hu : binary u) : binary u⁻¹ := by
  rcases hu with rfl|rfl
  · exact Or.inl inv_one
  · exact Or.inr (inv_eq_of_mul_eq_one_left minusOne_mul_self)

private lemma binary_flip (n : ℕ) (l : Link 4 n) : binary (flip n l) := by
  unfold WilsonPersistentDefect.flip
  split <;> simp [binary]

private lemma binary_path (l : Link 4 n) (i : Cell 4) :
    binary (path (flip (doubleIndex n)) l i) := by
  have hc (x : Site 4 n) : binary (connector (flip (doubleIndex n)) x i) := by
    rw [connector_flip]
    split <;> simp [binary]
  exact binary_mul (binary_mul (binary_mul (hc _) (binary_flip _ _))
    (binary_flip _ _)) (binary_inv (hc _))

private lemma sign_choice (l : Link 4 n) (i : Cell 4) :
    ∃ t : ℝ, |t| = 1 ∧ quaternion (path (flip (doubleIndex n)) l i) =
      t • quaternion (flip n l) := by
  rcases binary_path l i with h|h <;> rcases binary_flip n l with g|g
  · exact ⟨1, abs_one, by simp [h,g]⟩
  · exact ⟨-1, by norm_num, by simp [h,g,quaternion_minusOne]⟩
  · exact ⟨-1, by norm_num, by simp [h,g,quaternion_minusOne]⟩
  · exact ⟨1, abs_one, by simp [h,g]⟩

private lemma signed_rows (U : Field (doubleIndex n)) (l : Link 4 n) :
    ∃ C : ℍ, mean (U * flip (doubleIndex n)) l = C * quaternion (flip n l) ∧
      ‖mean U l + C‖ ≤ 1 + lengthAt l.1 l.2 ∧ ‖mean U l - C‖ ≤ 1 - lengthAt l.1 l.2 := by
  choose t ht he using sign_choice l
  let w := fun _ : Cell 4 => (1/16:ℝ)
  let P := fun i : Cell 4 => quaternion (path U l i)
  have h1 : ∑ i, w i = 1 := by norm_num [w,Cell]
  have hm : ∑ i, w i * t i = lengthAt l.1 l.2 := by
    apply smul_left_injective ℝ (show quaternion (flip n l) ≠ 0 from
      norm_ne_zero_iff.mp (by simp))
    dsimp only
    rw [sum_smul, ← center]
    simp only [mean, he, w, mul_smul, smul_sum]
  have hg := signed_parts (fun i _ => show 0 ≤ w i by unfold w; norm_num)
    h1 (fun i _ => (ht i).le) hm (P := P) (fun i _ => by simp [P])
  have ha : mean U l = ∑ i, w i • P i := by rw [mean, smul_sum]
  refine ⟨∑ i, (w i*t i) • P i, ?_, ha.symm ▸ hg.2⟩
  have hb (i : Cell 4) : path (U * flip (doubleIndex n)) l i =
      path U l i * path (flip (doubleIndex n)) l i := path_central U (shift _) _ _
  simp only [mean, hb, quaternion_mul, he, mul_smul_comm, smul_sum, sum_mul,
    smul_mul_assoc, P, w, mul_smul]

def incident (n : ℕ) : Finset (Link 4 n) := univ.filter fun l =>
  l.1 = 0 ∨ l.1 + step l.2 = 0

@[simp] theorem card_incident (n : ℕ) : #(incident n) = 8 := by
  have hn (μ : Fin 4) : (step (n := n) μ : Site 4 n) ≠ 0 := by
    have : Fact (1 < n+3) := ⟨by omega⟩
    intro h
    have h' := congrFun h μ
    simp [step] at h'
  rw [incident, card_filter, Fintype.sum_prod_type, sum_comm]
  have hs (μ : Fin 4) : (∑ x : Site 4 n,
      if x = 0 ∨ x + step μ = 0 then 1 else 0 : ℕ) = 2 := by
    have hm (x : Site 4 n) : (if x = 0 ∨ x + step μ = 0 then 1 else 0 : ℕ) =
        (if x = 0 then 1 else 0) + (if x + step μ = 0 then 1 else 0) := by
      by_cases hx : x = 0 <;> simp [hx, hn]
    simp_rw [hm, sum_add_distrib, add_eq_zero_iff_eq_neg]
    simp
  simp [hs]

def localTest (l : Link 4 n) (U : Field (doubleIndex n)) :=
  ∑ p ∈ near l, plaquetteAction p U

def patch (n : ℕ) : C(Field (doubleIndex n), ℝ) :=
  ⟨fun U => ∑ l ∈ incident n, localTest l U, by unfold localTest; fun_prop⟩

private lemma local_le (l : Link 4 n) (U : Field (doubleIndex n)) :
    1-‖mean U l‖^2 ≤ localTest l U := by
  have h := dispersion_local U l
  have h₀ : 0 ≤ localTest l U := sum_nonneg fun p _ => by
    rw [plaquetteAction_apply]; exact (potential_bounds _).1
  unfold localTest at *
  linarith

theorem two_patches (U : Field (doubleIndex n)) :
    8 ≤ patch n U + patch n (U * flip (doubleIndex n)) := by
  have h (l : Link 4 n) (hl : l ∈ incident n) :
      1 ≤ localTest l U + localTest l (U * flip (doubleIndex n)) := by
    obtain ⟨C,he,hp,hm⟩ := signed_rows U l
    have he' := dispersion_local (U * flip (doubleIndex n)) l
    rw [he, norm_mul, norm_quaternion, mul_one] at he'
    have h₀ : lengthAt l.1 l.2 ^ 2 ≤ 1/64 := by
      rw [lengthAt, ite_eq_left (mem_filter.mp hl).2]
      split <;> norm_num
    unfold localTest
    linarith only [signed_energy hp hm, h₀, dispersion_local U l, he']
  simp only [patch, ContinuousMap.coe_mk, ← sum_add_distrib]
  simpa using sum_le_sum h

private lemma fixed_row (U : Field (doubleIndex n)) (l : Link 4 n)
    (hl : l ∉ incident n) :
    mean (U * flip (doubleIndex n)) l = mean U l ∧ flip n l = 1 := by
  simp only [incident, mem_filter, mem_univ, true_and, not_or] at hl
  obtain ⟨x,μ⟩ := l
  obtain ⟨hx,hy⟩ := hl
  refine ⟨?_, by simp [WilsonPersistentDefect.flip,hx]⟩
  have he (i : Cell 4) : path (U * flip (doubleIndex n)) (x,μ) i = path U (x,μ) i := by
    rw [show path (U * flip (doubleIndex n)) (x,μ) i =
        path U (x,μ) i * path (flip (doubleIndex n)) (x,μ) i from path_central U (shift _) _ _,
      ordinary hx hy, mul_one]
  simp only [mean, he]

theorem kernel {s a : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (hu : a ≤ 1)
    (U : Field (doubleIndex n)) (V : Field n) :
    Real.log (density n s (V,U)) -
        Real.log (density n s (V * flip n,U * flip (doubleIndex n))) ≤
      8 * (-(3/2) * Real.log a + s*a) + s*(1+a⁻¹)*patch n U := by
  let D (l : Link 4 n) := Real.log (rho s (mean U l) (V l)) -
    Real.log (rho s (mean (U * flip (doubleIndex n)) l) (V l * flip n l))
  have hd : ∑ l, D l = ∑ l ∈ incident n, D l := by
    refine (sum_subset (subset_univ _) ?_).symm
    intro l _ hl
    obtain ⟨hm,hf⟩ := fixed_row U l hl
    simp [D, hm, hf]
  have h (l : Link 4 n) (_ : l ∈ incident n) :
      D l ≤ (-(3/2) * Real.log a + s*a) + s*(1+a⁻¹)*localTest l U := by
    obtain ⟨C,he,hp,hm⟩ := signed_rows U l
    have h₀ : 0 ≤ lengthAt l.1 l.2 := by unfold lengthAt; split_ifs <;> norm_num
    unfold D
    rw [he, rho_right]
    refine (uniform_ratio hs ha hu h₀ (norm_mean_le U l) hp hm (V l)).trans ?_
    exact add_le_add_right (mul_le_mul_of_nonneg_left (local_le _ _) (by positivity)) _
  simp only [SU2WilsonAveragedBlock.density, ContinuousMap.coe_mk, Pi.mul_apply]
  rw [Real.log_prod (fun l _ => (rho_pos _ _ _).ne'),
    Real.log_prod (fun l _ => (rho_pos _ _ _).ne'), ← sum_sub_distrib, hd]
  refine (sum_le_sum h).trans_eq ?_
  simp [sum_add_distrib, ← mul_sum, patch]
  ring

theorem original (U : Field n) : totalAction n (U * flip n) ≤ totalAction n U + 12 := by
  rw [← WilsonPersistentDefect.action n]
  simp only [totalAction_apply, Pi.mul_apply, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  have h : holonomy (fun i => U (linkAt p i) * flip n (linkAt p i)) =
      holonomy (fun i => U (linkAt p i)) * holonomy (fun i => flip n (linkAt p i)) :=
    holonomy_central _ (fun i => shift n (linkAt p i))
  have hb : binary (holonomy (fun i => flip n (linkAt p i))) :=
    binary_mul (binary_mul (binary_mul (binary_flip _ _) (binary_flip _ _))
      (binary_inv (binary_flip _ _))) (binary_inv (binary_flip _ _))
  rw [h]
  rcases hb with g|g
  · rw [g, mul_one, SU2WilsonAssembly.Periodic.potential_one, add_zero]
  · have hm : SU2WilsonBlockIntegration.potential minusOne = 2 := by
      rw [Thermal.potential_eq, scalar_eq_quaternion_re, quaternion_minusOne]
      norm_num
    rw [g,hm]
    exact (potential_bounds _).2.trans (le_add_of_nonneg_left (potential_bounds _).1)

/-- Count plaquette occurrences, retaining repetitions between patches. -/
theorem patch_size (n : ℕ) :
    (∑ l ∈ incident n, #(near l)) ≤ 480 := by
  let width (μ : Fin 4) (π : Plane 4) (i : Fin 4) :=
    (if i = μ then 4 else 2 : ℕ) - (if i = π.1.1 ∨ i = π.1.2 then 1 else 0)
  have hc : ∀ μ, (∑ π : Plane 4, ∏ i, width μ π i) = 60 := by
    unfold width
    decide +kernel
  have he (l : Link 4 n) : #(near l) ≤ 60 := by
    let B := (π : Plane 4) × ((i : Fin 4) → Fin (width l.2 π i))
    let g (p : ↥(near l)) : B :=
      ⟨p.val.2, fun i => ⟨(p.val.1 i - doubleSite l.1 i).val, by
        have h := (mem_filter.mp p.property).2 i
        unfold width
        split_ifs at * <;> omega⟩⟩
    have hg : Function.Injective g := by
      rintro ⟨⟨x,π⟩,hx⟩ ⟨⟨y,σ⟩,hy⟩ h
      have hp : π = σ := congrArg Sigma.fst h
      subst σ
      have he := (Sigma.mk.inj h).2
      have hf := eq_of_heq he
      suffices x = y by subst y; rfl
      funext i
      have heq : (x i - doubleSite l.1 i).val = (y i - doubleSite l.1 i).val :=
        congrArg (@Fin.val (width l.2 π i)) (congrFun hf i)
      exact sub_left_injective (ZMod.val_injective _ heq)
    simpa [B, Fintype.card_sigma, Fintype.card_pi, hc] using Fintype.card_le_of_injective g hg
  exact (sum_le_sum (s := incident n) (fun l _ => he l)).trans_eq (by simp)

end Mettapedia.QuantumTheory.YangMills.WilsonPersistentSource
