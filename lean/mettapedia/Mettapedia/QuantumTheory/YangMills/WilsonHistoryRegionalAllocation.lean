/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonHistoryLocalConfinement
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentSourceGeometry
import Mettapedia.QuantumTheory.YangMills.WilsonLatticeWindows

/-!
# Regional allocation of the normalized history cost

Erasing the exterior of a box localizes the lower history bound. Only
factors crossing its collar incur an error. Averaging the resulting
nonnegative box costs retains a positive coordinate term and leaves
nonnegative factors on their original supports. The finest Wilson terms
outside the reference-flat family keep their exact costs.
-/

set_option autoImplicit false
noncomputable section
open Finset Filter
open scoped Classical ContDiff Quaternion Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonHistoryRegionalAllocation

section Finite

variable {ι F B X : Type*} [Fintype ι] [DecidableEq ι] [Fintype F] [Fintype B]

def massOn (ψ : X → ℝ) (Q : Finset ι) (u : ι → X) : ℝ :=
  ∑ i ∈ Q, ψ (u i)

def onBox (S : F → Finset ι) (Q : Finset ι) : Finset F :=
  univ.filter (fun f => S f ⊆ Q)

def boxCost (ψ : X → ℝ) (S : F → Finset ι) (H : F → (ι → X) → ℝ)
    (c J : ℝ) (Q E : Finset ι) (u : ι → X) : ℝ :=
  (∑ f ∈ onBox S Q, H f u) - c * massOn ψ Q u + J * massOn ψ E u

def coverage (Q : B → Finset ι) (T : Finset ι) : ℝ :=
  ((univ.filter (fun x : B => T ⊆ Q x)).card : ℝ)

def residualFactor (S : F → Finset ι) (H : F → (ι → X) → ℝ)
    (Q : B → Finset ι) (q : ℝ) (f : F) (u : ι → X) : ℝ :=
  (1 - coverage Q (S f) / q) * H f u

omit [Fintype ι] in
theorem boxCost_depends (ψ : X → ℝ) (S : F → Finset ι) (H : F → (ι → X) → ℝ)
    (c J : ℝ) (Q E : Finset ι) (hE : E ⊆ Q)
    (hH : ∀ f, WilsonLocalResponse.DependsOn (S f) (H f)) :
    WilsonLocalResponse.DependsOn Q (boxCost ψ S H c J Q E) := by
  intro u v huv
  have hmass (T : Finset ι) (hT : T ⊆ Q) : massOn ψ T u = massOn ψ T v :=
    sum_congr rfl fun i hi => congrArg ψ (huv i (hT hi))
  have hsum : (∑ f ∈ onBox S Q, H f u) = ∑ f ∈ onBox S Q, H f v :=
    sum_congr rfl fun f hf => hH f u v fun i hi => huv i ((mem_filter.mp hf).2 hi)
  rw [boxCost, boxCost, hsum, hmass Q Subset.rfl, hmass E hE]

omit [Fintype ι] [Fintype F] in
theorem residualFactor_depends (S : F → Finset ι) (H : F → (ι → X) → ℝ)
    (Q : B → Finset ι) (q : ℝ) (f : F)
    (hH : WilsonLocalResponse.DependsOn (S f) (H f)) :
    WilsonLocalResponse.DependsOn (S f) (residualFactor S H Q q f) := by
  intro u v huv
  rw [residualFactor, residualFactor, hH u v huv]

private def eraseOutside (o : X) (Q : Finset ι) (u : ι → X) : ι → X :=
  fun i => if i ∈ Q then u i else o

omit [Fintype ι] in
private lemma massOn_eraseOutside (ψ : X → ℝ) {o : X} (hψ : ψ o = 0)
    (T Q : Finset ι) (u : ι → X) :
    massOn ψ T (eraseOutside o Q u) = massOn ψ (T ∩ Q) u := by
  have he : T ∩ Q = T.filter (fun i => i ∈ Q) := by ext i; simp
  rw [he, massOn, massOn, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ Q <;> simp [eraseOutside, hi, hψ]

private lemma factor_le_support (ψ : X → ℝ) {o : X} (hψ : ψ o = 0)
    (S : F → Finset ι) (H : F → (ι → X) → ℝ) (C : ℝ)
    (hH : ∀ f u, 0 ≤ H f u)
    (hdepends : ∀ f, WilsonLocalResponse.DependsOn (S f) (H f))
    (hupper : ∀ u, (∑ f, H f u) ≤ C * massOn ψ univ u) (f : F) (u : ι → X) :
    H f u ≤ C * massOn ψ (S f) u := by
  let v := eraseOutside o (S f) u
  have hv : H f u = H f v := hdepends f u v (fun i hi => by simp [v, eraseOutside, hi])
  rw [hv]
  refine (single_le_sum (f := fun a => H a v) (fun a _ => hH a v) (mem_univ f)).trans ?_
  simpa only [v, massOn_eraseOutside ψ hψ, univ_inter] using hupper v

omit [Fintype B] in
/-- The factors reading a set retain its on-site lower bound after paying
only the fixed values in their one-factor collar. The two erasures keep
each factor in the sum unchanged on its actual support. -/
theorem reading_sum_bounds (ψ : X → ℝ) {o : X} (hψ : ψ o = 0) (hψ' : ∀ x, 0 ≤ ψ x)
    (S : F → Finset ι) (H : F → (ι → X) → ℝ) {c C : ℝ} (hc : 0 ≤ c)
    (hH : ∀ f u, 0 ≤ H f u) (hdep : ∀ f, WilsonLocalResponse.DependsOn (S f) (H f))
    (hlo : ∀ u, c * massOn ψ univ u ≤ ∑ f, H f u)
    (hhi : ∀ u, (∑ f, H f u) ≤ C * massOn ψ univ u)
    (D Q : Finset ι) (hDQ : D ⊆ Q) (hQ : ∀ f, (∃ i ∈ S f, i ∈ D) → S f ⊆ Q)
    (u : ι → X) :
    let A : Finset F := univ.filter (fun f => ∃ i ∈ S f, i ∈ D)
    c * massOn ψ D u - C * massOn ψ (Q \ D) u ≤ (∑ f ∈ A, H f u) ∧
      (∑ f ∈ A, H f u) ≤ C * massOn ψ Q u := by
  intro A
  let v := eraseOutside o Q u
  let w := eraseOutside o (Q \ D) u
  have hv : (∑ f ∈ A, H f v) = ∑ f ∈ A, H f u := by
    apply sum_congr rfl
    intro f hf
    exact hdep f v u (fun i hi => by
      have h := hQ f (mem_filter.mp hf).2 hi
      simp [v, eraseOutside, h])
  have hw : (∑ f ∈ univ \ A, H f v) = ∑ f ∈ univ \ A, H f w := by
    apply sum_congr rfl
    intro f hf
    have hf' : f ∉ A := (mem_sdiff.mp hf).2
    apply hdep f v w
    intro i hi
    have hiD : i ∉ D := fun h => hf' (mem_filter.mpr ⟨mem_univ f, i, hi, h⟩)
    simp [v, w, eraseOutside, hiD]
  have hC (t : Finset F) (z : ι → X) : (∑ f ∈ t, H f z) ≤ C * massOn ψ univ z :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ t) (fun f _ _ => hH f z)).trans (hhi z)
  have hvMass : massOn ψ univ v = massOn ψ Q u := by
    simp only [v, massOn_eraseOutside ψ hψ, univ_inter]
  have hwMass : massOn ψ univ w = massOn ψ (Q \ D) u := by
    simp only [w, massOn_eraseOutside ψ hψ, univ_inter]
  have hD : c * massOn ψ D u ≤ c * massOn ψ univ v := by
    rw [hvMass]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hDQ (fun i _ _ => hψ' (u i))) hc
  have hsplit := sum_sdiff (f := fun f => H f v) (subset_univ A)
  have hcomp := hC (univ \ A) w
  rw [hwMass, ← hw] at hcomp
  refine ⟨?_, ?_⟩
  · have hh := hD.trans (hlo v)
    rw [← hsplit, hv] at hh
    linarith only [hh, hcomp]
  · simpa only [hv, hvMass] using hC A v

omit [Fintype ι] in
private lemma sum_inter_massOn_le (ψ : X → ℝ) (hψ : ∀ x, 0 ≤ ψ x)
    (S : F → Finset ι) (E : Finset ι) (u : ι → X) (D : ℝ)
    (hinc : ∀ i, (((univ : Finset F).filter (fun f => i ∈ S f)).card : ℝ) ≤ D) :
    (∑ f, massOn ψ (S f ∩ E) u) ≤ D * massOn ψ E u := by
  have he (f : F) : S f ∩ E = E.filter (fun i => i ∈ S f) := by ext i; simp [and_comm]
  simp_rw [he, massOn, sum_filter]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hinc i) (hψ _)

/-- Localize a coercive sum of literal factors by erasing the exterior.
The upper factor bound is obtained by erasing outside its own support. -/
theorem boxCost_nonneg (ψ : X → ℝ) {o : X} (hψ : ψ o = 0) (hψ' : ∀ x, 0 ≤ ψ x)
    (S : F → Finset ι) (H : F → (ι → X) → ℝ)
    {c C D : ℝ} (hC : 0 ≤ C) (Q E : Finset ι)
    (hH : ∀ f u, 0 ≤ H f u)
    (hdepends : ∀ f, WilsonLocalResponse.DependsOn (S f) (H f))
    (hlower : ∀ u, c * massOn ψ univ u ≤ ∑ f, H f u)
    (hupper : ∀ u, (∑ f, H f u) ≤ C * massOn ψ univ u)
    (hinc : ∀ i, (((univ : Finset F).filter (fun f => i ∈ S f)).card : ℝ) ≤ D)
    (hcollar : ∀ f, ¬S f ⊆ Q → S f ∩ Q ⊆ E) (u : ι → X) :
    0 ≤ boxCost ψ S H c (C*D) Q E u := by
  let v := eraseOutside o Q u
  have hsum : (∑ f, H f v) ≤
      (∑ f ∈ onBox S Q, H f u) + C * ∑ f, massOn ψ (S f ∩ E) u := by
    rw [onBox, sum_filter, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro f _
    by_cases hsub : S f ⊆ Q
    · have he : H f v = H f u := hdepends f v u (fun i hi => by
        simp [v, eraseOutside, hsub hi])
      rw [he, ite_eq_left hsub]
      exact le_add_of_nonneg_right (mul_nonneg hC (sum_nonneg (fun _ _ => hψ' _)))
    · rw [ite_eq_right hsub, zero_add]
      have hu := factor_le_support ψ hψ S H C hH hdepends hupper f v
      rw [show v = eraseOutside o Q u from rfl, massOn_eraseOutside ψ hψ] at hu
      apply hu.trans
      apply mul_le_mul_of_nonneg_left _ hC
      exact sum_le_sum_of_subset_of_nonneg
        (fun i hi => mem_inter.mpr ⟨(mem_inter.mp hi).1, hcollar f hsub hi⟩)
        (fun i _ _ => hψ' _)
  have hw := (hlower v).trans (hsum.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sum_inter_massOn_le ψ hψ' S E u D hinc) hC)))
  rw [show v = eraseOutside o Q u from rfl, massOn_eraseOutside ψ hψ, univ_inter] at hw
  unfold boxCost
  linarith only [hw]

theorem residualFactor_nonneg (ψ : X → ℝ) {o : X} (hψ : ψ o = 0)
    (S : F → Finset ι) (H : F → (ι → X) → ℝ) (C : ℝ)
    (hH : ∀ f u, 0 ≤ H f u)
    (hdepends : ∀ f, WilsonLocalResponse.DependsOn (S f) (H f))
    (hupper : ∀ u, (∑ f, H f u) ≤ C * massOn ψ univ u)
    (Q : B → Finset ι) {q : ℝ} (hq : 0 < q)
    (hQ : ∀ i, coverage Q {i} = q) (f : F) (u : ι → X) :
    0 ≤ residualFactor S H Q q f u := by
  unfold residualFactor
  by_cases hS : (S f).Nonempty
  · obtain ⟨i, hi⟩ := hS
    have hcov : coverage Q (S f) ≤ coverage Q {i} := by
      unfold coverage
      have hsub : (univ.filter (fun x : B => S f ⊆ Q x)) ⊆
          univ.filter (fun x : B => {i} ⊆ Q x) := fun x hx =>
        mem_filter.mpr ⟨mem_univ x, singleton_subset_iff.mpr ((mem_filter.mp hx).2 hi)⟩
      exact_mod_cast card_le_card hsub
    rw [hQ i] at hcov
    exact mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ hq).mpr (by simpa using hcov))) (hH _ _)
  · have he := not_nonempty_iff_eq_empty.mp hS
    have hzero := factor_le_support ψ hψ S H C hH hdepends hupper f u
    rw [he, massOn, sum_empty, mul_zero] at hzero
    rw [le_antisymm hzero (hH _ _), mul_zero]

private lemma sum_massOn_eq (ψ : X → ℝ) (Q : B → Finset ι) (q : ℝ)
    (hQ : ∀ i, coverage Q {i} = q) (u : ι → X) :
    (∑ x, massOn ψ (Q x) u) = q * massOn ψ univ u := by
  have hs (x : B) : massOn ψ (Q x) u = ∑ i, if i ∈ Q x then ψ (u i) else 0 := by
    rw [← sum_filter]
    simp [massOn]
  simp_rw [hs]
  rw [massOn, sum_comm, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h := hQ i
  simpa only [coverage, singleton_subset_iff] using congrArg (· * ψ (u i)) h

/-- Average the regional comparisons exactly. Each coordinate has the
same box multiplicity and the same collar multiplicity. -/
theorem sum_eq_regionalAllocation (ψ : X → ℝ) (S : F → Finset ι)
    (H : F → (ι → X) → ℝ) (Q E : B → Finset ι) (c J : ℝ)
    {q b : ℝ} (hq : q ≠ 0) (hQ : ∀ i, coverage Q {i} = q)
    (hE : ∀ i, coverage E {i} = b) (u : ι → X) :
    (∑ f, H f u) =
      (c-J*b/q) * massOn ψ univ u +
        (∑ x, boxCost ψ S H c J (Q x) (E x) u / q) +
        ∑ f, residualFactor S H Q q f u := by
  have hs : (∑ x, ∑ f ∈ onBox S (Q x), H f u) =
      ∑ f, coverage Q (S f) * H f u := by
    simp_rw [onBox, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro f _
    rw [← sum_filter, sum_const, nsmul_eq_mul, coverage]
  simp only [boxCost, residualFactor, sub_mul, sum_sub_distrib, sum_add_distrib,
    ← sum_div, ← mul_sum]
  rw [hs, sum_massOn_eq ψ Q q hQ, sum_massOn_eq ψ E b hE]
  have he : (∑ f, coverage Q (S f) / q * H f u) =
      (∑ f, coverage Q (S f) * H f u) / q := by
    simp_rw [div_mul_eq_mul_div, ← sum_div]
  rw [he]
  field_simp [hq]
  ring

end Finite

section Translation

variable {G ι : Type*} [AddGroup G] [Fintype G] [DecidableEq G] [Fintype ι] [DecidableEq ι]

/-- Take the coordinates whose projected bases lie in a translate of
the chosen shape. The coordinate multiplicities over sites may vary. -/
def translatedBox (origin : ι → G) (shape : Finset G) (x : G) : Finset ι :=
  univ.filter (fun i => origin i - x ∈ shape)

theorem coverage_translatedBox (origin : ι → G) (shape : Finset G) (i : ι) :
    coverage (translatedBox origin shape) {i} = shape.card := by
  have he :
      (univ.filter (fun x : G => {i} ⊆ translatedBox origin shape x)) =
        shape.map ((Equiv.subLeft (origin i)).symm.toEmbedding) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, singleton_subset_iff, translatedBox, Finset.mem_map]
    let e := Equiv.subLeft (origin i)
    change e x ∈ shape ↔ ∃ z ∈ shape, e.symm z = x
    constructor
    · intro hx
      exact ⟨e x, hx, e.symm_apply_apply x⟩
    · rintro ⟨z, hz, rfl⟩
      simpa only [e.apply_symm_apply] using hz
  rw [coverage, he, card_map]

end Translation

section Wilson

open StrongCouplingCrossing (Site Plaquette linkAt holonomy dist_link_eq position norm_coordinateCircle_eq)
open WilsonDyadicGeometry (scaleIndex)
open SU2WilsonAveragedBlock (Field)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential potential_bounds)
open SU2WilsonAveragedRootedHistory (NoiseIndex NoiseConfig noisePotential)
open SU2WilsonAveragedRegional (FactorIndex factorSupport factor_incidence_le fineSupport)
open SU2WilsonAveragedFixedRoot (fixedChart fixedCost fixedRootMap referenceFamily)
open SU2WilsonAveragedHaarHistory (HistoryTangent)
open SU2WilsonCoordinates (expChart expChart_zero potential_expChart quaternion)
open SU2HaarLaplace (coordinateMass tendsto_div_sq_of_contDiffAt)
open WilsonHistoryLocalConfinement (fluctuationFactor fluctuationFactor_depends fluctuationFactor_nonneg
  sum_fluctuationFactor_bounds confinementFactor confinementFactor_pos upperCostFactor
  fluctuationPlaquettes fixedCost_eq_fluctuationFactors_add fixedChart_plaquetteSum_second_lower_on_support)
open SU2WilsonAveragedLaplace (finestField)
open SU2WilsonAveragedResolvent (origin)
open WilsonCurrentSourceGeometry (factorSupport_distance)
open WilsonLatticeWindows (interval card_interval)

/-- Full-group lower and upper costs of the actual normalized factors
reading a mask, with the collar values paid on the same rooted fiber. -/
theorem fluctuation_reading_sum_bounds {β : ℝ} (hβ : 0 ≤ β)
    (n j : ℕ) (V : Field n) (D Q : Finset (NoiseIndex n j)) (hDQ : D ⊆ Q)
    (hQ : ∀ f, (∃ i ∈ factorSupport n j f, i ∈ D) → factorSupport n j f ⊆ Q)
    (u : NoiseConfig n j) :
    let A : Finset (FactorIndex n j) := univ.filter (fun f => ∃ i ∈ factorSupport n j f, i ∈ D)
    β * (confinementFactor 4 j)⁻¹ * massOn potential D u - 58 * β * massOn potential (Q \ D) u ≤
      (∑ f ∈ A, fluctuationFactor n j β 4 V f u) ∧
    (∑ f ∈ A, fluctuationFactor n j β 4 V f u) ≤ 58 * β * massOn potential Q u := by
  have hl (w : NoiseConfig n j) :=
    (sum_fluctuationFactor_bounds hβ (by norm_num : (0 : ℝ) < 4) n j V w).1
  have hh (w : NoiseConfig n j) :=
    (sum_fluctuationFactor_bounds hβ (by norm_num : (0 : ℝ) < 4) n j V w).2
  have hu : ∀ w, (∑ f, fluctuationFactor n j β 4 V f w) ≤ 58 * β * massOn potential univ w := by
    intro w
    simpa only [upperCostFactor, noisePotential, massOn, mul_comm β,
      show (48 + (5 / 2 : ℝ) * 4) = 58 by norm_num] using hh w
  exact reading_sum_bounds potential SU2WilsonAssembly.Periodic.potential_one
    (fun x => (potential_bounds x).1) (factorSupport n j) (fluctuationFactor n j β 4 V)
    (mul_nonneg hβ (inv_nonneg.mpr (confinementFactor_pos (by norm_num) j).le))
    (fluctuationFactor_nonneg hβ (by norm_num) n j V) (fluctuationFactor_depends n j β 4 V)
    hl hu D Q hDQ hQ u

/-- The regional allocation for the actual history. The kernel terms in
the split are the literal normalized costs. Curved inherited Wilson
terms outside the reference-flat factors are preserved in the identity. -/
theorem fixedCost_regionalAllocation {B : Type*} [Fintype B] {β : ℝ} (hβ : 0 < β)
    (n j : ℕ) (V : Field n) (Q E : B → Finset (NoiseIndex n j))
    {q b : ℝ} (hq : 0 < q)
    (hQ : ∀ i, coverage Q {i} = q) (hE : ∀ i, coverage E {i} = b)
    (hcollar : ∀ x f, ¬factorSupport n j f ⊆ Q x → factorSupport n j f ∩ Q x ⊆ E x)
    (hb : 3886*b/q ≤ (confinementFactor 4 j)⁻¹ / 2) :
    let c := β * (confinementFactor 4 j)⁻¹
    let H := fluctuationFactor n j β 4 V
    let G := fun x u => boxCost potential (factorSupport n j) H c (3886*β) (Q x) (E x) u / q
    let W := residualFactor (factorSupport n j) H Q q
    c/2 ≤ c-(3886*β)*b/q ∧
      (∀ x u, 0 ≤ G x u) ∧ (∀ f u, 0 ≤ W f u) ∧
      ∀ u, fixedCost n j β 4 V u =
        (c-(3886*β)*b/q)*noisePotential n j u + (∑ x, G x u) + (∑ f, W f u) +
          β * ∑ p ∈ univ \ fluctuationPlaquettes n j,
            SU2WilsonAssembly.ScaleTwo.plaquetteAction p
              (finestField n j (fixedRootMap n j V u)) := by
  let c := β * (confinementFactor 4 j)⁻¹
  let H := fluctuationFactor n j β 4 V
  have hu (u : NoiseConfig n j) :
      (∑ f, H f u) ≤ (58*β) * massOn potential univ u := by
    have h := (sum_fluctuationFactor_bounds hβ.le (by norm_num : (0 : ℝ) < 4) n j V u).2
    rw [show upperCostFactor 4 = 58 by norm_num [upperCostFactor]] at h
    simpa only [H, massOn, noisePotential, mul_comm β] using h
  have hl (u : NoiseConfig n j) : c * massOn potential univ u ≤ ∑ f, H f u :=
    (sum_fluctuationFactor_bounds hβ.le (by norm_num : (0 : ℝ) < 4) n j V u).1
  have hp : potential (1 : SU2) = 0 := SU2WilsonAssembly.Periodic.potential_one
  have hnon := fluctuationFactor_nonneg hβ.le (by norm_num : (0 : ℝ) ≤ 4) n j V
  have hdep := fluctuationFactor_depends n j β 4 V
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_left hb hβ.le
    calc
      c/2 = c - β * ((confinementFactor 4 j)⁻¹ / 2) := by dsimp [c]; ring
      _ ≤ c - β * (3886*b/q) := sub_le_sub_left hh _
      _ = c-(3886*β)*b/q := by ring
  · intro x u
    have hh := boxCost_nonneg potential hp (fun v => (potential_bounds v).1)
      (factorSupport n j) H (by positivity : 0 ≤ 58*β) (Q x) (E x)
      hnon hdep hl hu (D := 67) (fun i => by exact_mod_cast factor_incidence_le n j i)
      (hcollar x) u
    rw [show 58*β*67 = 3886*β by ring] at hh
    exact div_nonneg hh hq.le
  · exact residualFactor_nonneg potential hp (factorSupport n j) H (58*β) hnon hdep hu Q hq hQ
  · intro u
    rw [fixedCost_eq_fluctuationFactors_add]
    rw [sum_eq_regionalAllocation potential (factorSupport n j) H Q E c (3886*β) hq.ne' hQ hE u]
    rfl

private def siteBox (n a k : ℕ) : Finset (Site 4 n) :=
  Fintype.piFinset
    (fun _ : Fin 4 => (interval n k).map ((Equiv.addLeft (a : ZMod (n+3))).toEmbedding))

private theorem mem_siteBox {n a k : ℕ} (h : a+k ≤ n+3) (x : Site 4 n) :
    x ∈ siteBox n a k ↔ ∀ μ, a ≤ (x μ).val ∧ (x μ).val < a+k := by
  simp only [siteBox, Fintype.mem_piFinset, Finset.mem_map, interval, mem_image, mem_range]
  apply forall_congr'
  intro μ
  constructor
  · rintro ⟨z, ⟨m, hm, rfl⟩, hz⟩
    change (a : ZMod (n+3)) + (m : ZMod (n+3)) = x μ at hz
    rw [← Nat.cast_add] at hz
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  · rintro ⟨ha, hk⟩
    refine ⟨(((x μ).val-a : ℕ) : ZMod (n+3)), ⟨(x μ).val-a, by omega, rfl⟩, ?_⟩
    change (a : ZMod (n+3)) + (((x μ).val-a : ℕ) : ZMod (n+3)) = x μ
    rw [←Nat.cast_add, Nat.add_sub_of_le ha, ZMod.natCast_zmod_val]

private theorem card_siteBox {n a k : ℕ} (h : a+k ≤ n+3) : (siteBox n a k).card = k^4 := by
  rw [siteBox, Fintype.card_piFinset_const, card_map, card_interval (by omega)]

private theorem cast_site_coord_add_short {n k : ℕ} {a b : ZMod (n+3)}
    (hL : k ≤ n+3) (ha : 4 ≤ a.val) (hk : a.val+4 < k)
    (hd : (b-a).valMinAbs.natAbs ≤ 4) : b.val < k := by
  let z := (a.val : ℤ) + (b-a).valMinAbs
  have hlo : 0 ≤ z := by dsimp [z]; omega
  have hhi : z < k := by dsimp [z]; omega
  have hz : (z : ZMod (n+3)) = b := by
    simp only [z, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.coe_valMinAbs]
    abel
  have ht : z.toNat < n+3 := by omega
  rw [← Int.toNat_of_nonneg hlo, Int.cast_natCast] at hz
  rw [← hz, ZMod.val_natCast_of_lt ht]
  omega

private theorem retainedBox_collar {n j k : ℕ} (h₈ : 8 ≤ k) (hL : k ≤ n+3)
    (x : Site 4 n) (f : FactorIndex n j) :
    let a := fun i : NoiseIndex n j => (origin n j i).1
    let Q := siteBox n 0 k
    let E := Q \ siteBox n 4 (k-8)
    ¬factorSupport n j f ⊆ translatedBox a Q x →
      factorSupport n j f ∩ translatedBox a Q x ⊆ translatedBox a E x := by
  intro a Q E hcross i hi
  have hQ : a i - x ∈ Q := (mem_filter.mp (mem_inter.mp hi).2).2
  apply mem_filter.mpr
  refine ⟨mem_univ _, mem_sdiff.mpr ⟨hQ, ?_⟩⟩
  intro hcore
  apply hcross
  intro l hl
  have hd := factorSupport_distance n j f l i hl (mem_inter.mp hi).1
  rw [dist_link_eq] at hd
  apply mem_filter.mpr
  refine ⟨mem_univ _, (mem_siteBox (by omega : 0+k ≤ n+3) (a l-x)).mpr ?_⟩
  intro μ
  have hA := (mem_siteBox (by omega : 4+(k-8) ≤ n+3) (a i-x)).mp hcore μ
  have hμ := (dist_le_pi_dist (position (origin n j l)) (position (origin n j i)) μ).trans hd
  change dist (StrongCouplingCrossing.coordinateCircle n (a l μ))
      (StrongCouplingCrossing.coordinateCircle n (a i μ)) ≤ 4 at hμ
  rw [dist_eq_norm, ← map_sub, norm_coordinateCircle_eq] at hμ
  have he : (a l-x) μ - (a i-x) μ = a l μ-a i μ := by simp only [Pi.sub_apply]; abel
  have hshort : (((a l-x) μ - (a i-x) μ).valMinAbs.natAbs : ℝ) ≤ 4 := by rw [he]; exact hμ
  exact ⟨Nat.zero_le _, cast_site_coord_add_short (k := 0+k) (by omega) hA.1
    (by omega) (by exact_mod_cast hshort)⟩

private theorem fourth_sub_eight_le {x : ℝ} (h : 8 ≤ x) :
    x^4 - (x-8)^4 ≤ 32*x^3 := by
  calc
    _ = 8*(x^3 + x^2*(x-8) + x*(x-8)^2 + (x-8)^3) := by ring
    _ ≤ 8*(x^3 + x^2*x + x*x^2 + x^3) := by
      gcongr <;> linarith
    _ = _ := by ring

/-- The box side for a fixed history depth. If a torus is smaller than
this side, use the whole torus; there is then no collar. -/
def allocationSide (j : ℕ) : ℕ := ⌈248704 * confinementFactor 4 j⌉₊ + 8

def boxShape (n j : ℕ) : Finset (Site 4 n) :=
  if allocationSide j ≤ n+3 then siteBox n 0 (allocationSide j) else univ

def collarShape (n j : ℕ) : Finset (Site 4 n) :=
  if allocationSide j ≤ n+3 then boxShape n j \ siteBox n 4 (allocationSide j-8) else ∅

def historyBox (n j : ℕ) (x : Site 4 n) : Finset (NoiseIndex n j) :=
  translatedBox (fun i => (origin n j i).1) (boxShape n j) x

def historyCollar (n j : ℕ) (x : Site 4 n) : Finset (NoiseIndex n j) :=
  translatedBox (fun i => (origin n j i).1) (collarShape n j) x

theorem historyCollar_subset (n j : ℕ) (x : Site 4 n) :
    historyCollar n j x ⊆ historyBox n j x := by
  intro i hi
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  have h : (origin n j i).1 - x ∈ collarShape n j := (mem_filter.mp hi).2
  unfold collarShape at h
  split_ifs at h
  · exact (mem_sdiff.mp h).1
  · exact (notMem_empty _ h).elim

private theorem boxShape_card_pos (n j : ℕ) : 0 < (boxShape n j).card := by
  unfold boxShape
  split_ifs with h
  · rw [card_siteBox (by omega : 0+allocationSide j ≤ n+3)]
    have : 0 < allocationSide j := by unfold allocationSide; omega
    positivity
  · exact card_pos.mpr univ_nonempty

private theorem historyCollar_covers (n j : ℕ) (x : Site 4 n) (f : FactorIndex n j) :
    ¬factorSupport n j f ⊆ historyBox n j x →
      factorSupport n j f ∩ historyBox n j x ⊆ historyCollar n j x := by
  by_cases h : allocationSide j ≤ n+3
  · have h₈ : 8 ≤ allocationSide j := by unfold allocationSide; omega
    simpa only [historyBox, historyCollar, boxShape, collarShape, ite_eq_left h] using
      retainedBox_collar h₈ h x f
  · simp [historyBox, boxShape, translatedBox, h]

private theorem historyCollar_price (n j : ℕ) :
    3886 * ((collarShape n j).card : ℝ) / (boxShape n j).card ≤
      (confinementFactor 4 j)⁻¹ / 2 := by
  have hc := confinementFactor_pos (by norm_num : (0 : ℝ) < 4) j
  by_cases h : allocationSide j ≤ n+3
  · let k := allocationSide j
    have h₈ : 8 ≤ k := by dsimp [k, allocationSide]; omega
    have hK : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have he : (boxShape n j).card = k^4 := by
      simp only [boxShape, ite_eq_left h]
      exact card_siteBox (by omega : 0+k ≤ n+3)
    have hb : (collarShape n j).card + (k-8)^4 = k^4 := by
      have hsub : siteBox n 4 (k-8) ⊆ boxShape n j := by
        intro z hz
        simp only [boxShape, ite_eq_left h]
        apply (mem_siteBox (by omega : 0+k ≤ n+3) z).mpr
        have hi := (mem_siteBox (by omega : 4+(k-8) ≤ n+3) z).mp hz
        intro μ
        have hm := hi μ
        omega
      rw [collarShape, ite_eq_left h, ← card_siteBox (by omega : 4+(k-8) ≤ n+3),
        card_sdiff_add_card_eq_card hsub, he]
    have hb' : (collarShape n j).card ≤ (32 : ℝ)*(k : ℝ)^3 := by
      have heq : ((collarShape n j).card : ℝ) + (((k-8 : ℕ) : ℝ))^4 = (k : ℝ)^4 := by
        exact_mod_cast hb
      rw [Nat.cast_sub h₈] at heq
      exact (le_sub_iff_add_le.mpr heq.le).trans
        (fourth_sub_eight_le (by exact_mod_cast h₈))
    have hk : 248704 * confinementFactor 4 j ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [k, allocationSide]; push_cast; linarith)
    rw [he, Nat.cast_pow]
    calc
      _ ≤ 3886 * (32*(k : ℝ)^3) / (k : ℝ)^4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb' (by norm_num)) (by positivity)
      _ = 124352 / (k : ℝ) := by field_simp [hK.ne']; ring
      _ ≤ (confinementFactor 4 j)⁻¹ / 2 := by
        rw [← one_div, div_div]
        apply (div_le_div_iff₀ hK (by positivity)).mpr
        linarith only [hk]
  · rw [collarShape, ite_eq_right h, card_empty, Nat.cast_zero, mul_zero, zero_div]
    positivity

def reserve (n j : ℕ) (β : ℝ) : ℝ :=
  β * (confinementFactor 4 j)⁻¹ -
    (3886*β) * (collarShape n j).card / (boxShape n j).card

def historyBoxCost (n j : ℕ) (β : ℝ) (V : Field n) (x : Site 4 n)
    (u : NoiseConfig n j) : ℝ :=
  boxCost potential (factorSupport n j) (fluctuationFactor n j β 4 V)
    (β * (confinementFactor 4 j)⁻¹) (3886*β) (historyBox n j x) (historyCollar n j x) u /
      (boxShape n j).card

def historyResidualFactor (n j : ℕ) (β : ℝ) (V : Field n) (f : FactorIndex n j) :
    NoiseConfig n j → ℝ :=
  residualFactor (factorSupport n j) (fluctuationFactor n j β 4 V)
    (historyBox n j) (boxShape n j).card f

/-- The on-site reserve with any selected box and residual terms. -/
def selectedCost (n j : ℕ) (β : ℝ) (V : Field n) (T : Finset (Site 4 n))
    (R : Finset (FactorIndex n j)) (u : NoiseConfig n j) : ℝ :=
  reserve n j β * noisePotential n j u + (∑ x ∈ T, historyBoxCost n j β V x u) +
    ∑ f ∈ R, historyResidualFactor n j β V f u

theorem historyBoxCost_depends (n j : ℕ) (β : ℝ) (V : Field n) (x : Site 4 n) :
    WilsonLocalResponse.DependsOn (historyBox n j x) (historyBoxCost n j β V x) := by
  intro u v huv
  unfold historyBoxCost
  rw [boxCost_depends _ _ _ _ _ _ _ (historyCollar_subset n j x)
    (fluctuationFactor_depends n j β 4 V) u v huv]

theorem historyResidualFactor_depends (n j : ℕ) (β : ℝ) (V : Field n) (f : FactorIndex n j) :
    WilsonLocalResponse.DependsOn (factorSupport n j f) (historyResidualFactor n j β V f) :=
  residualFactor_depends _ _ _ _ _ (fluctuationFactor_depends n j β 4 V f)

/-- A fixed-depth, exact regional split on every implementing torus.
A lower bound for the reserve divided by beta, and the projected box
side, are chosen before the volume, retained field and beta. -/
theorem fixedCost_regionalBoxes {β : ℝ} (hβ : 0 < β) (n j : ℕ) (V : Field n) :
    β * (confinementFactor 4 j)⁻¹ / 2 ≤ reserve n j β ∧
      (∀ x u, 0 ≤ historyBoxCost n j β V x u) ∧
      (∀ f u, 0 ≤ historyResidualFactor n j β V f u) ∧
      ∀ u, fixedCost n j β 4 V u =
        reserve n j β * noisePotential n j u +
          (∑ x, historyBoxCost n j β V x u) + (∑ f, historyResidualFactor n j β V f u) +
          β * ∑ p ∈ univ \ fluctuationPlaquettes n j,
            SU2WilsonAssembly.ScaleTwo.plaquetteAction p
              (finestField n j (fixedRootMap n j V u)) :=
  fixedCost_regionalAllocation hβ n j V (historyBox n j) (historyCollar n j)
    (by exact_mod_cast boxShape_card_pos n j)
    (coverage_translatedBox _ _) (coverage_translatedBox _ _)
    (historyCollar_covers n j) (historyCollar_price n j)

private theorem fluctuationFactor_one {β : ℝ} (hβ : 0 < β) (n j : ℕ) (V : Field n)
    (f : FactorIndex n j) : fluctuationFactor n j β 4 V f 1 = 0 := by
  have hl := fluctuationFactor_nonneg hβ.le (by norm_num : (0 : ℝ) ≤ 4) n j V
  have hu := (sum_fluctuationFactor_bounds hβ.le (by norm_num : (0 : ℝ) < 4) n j V 1).2
  simp only [noisePotential, Pi.one_apply, SU2WilsonAssembly.Periodic.potential_one,
    sum_const_zero, mul_zero] at hu
  exact le_antisymm ((single_le_sum (fun f _ => hl f 1) (mem_univ f)).trans hu) (hl f 1)

private theorem contDiff_fluctuationFactor_ray (n j : ℕ) (β : ℝ) (V : Field n)
    (f : FactorIndex n j) (A : HistoryTangent n j) :
    ContDiff ℝ 2 (fun t : ℝ => fluctuationFactor n j β 4 V f (fun i => expChart ((t • A) i))) := by
  have hc : ContDiff ℝ 2 (WilsonCurrentScoreForcing.chartFactor n j β 4 V f) :=
    (WilsonCurrentScoreRemainder.analytic_chartFactor n j β 4 V f).of_le le_top
  have h := hc.comp (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) A).contDiff
  change ContDiff ℝ 2 (fun t : ℝ => SU2WilsonAveragedRegional.factorValue n j β 4 V f
    (fun i => expChart ((t • A) i))) at h
  cases f with
  | inl p =>
    by_cases hp : p ∈ fluctuationPlaquettes n j
    · simpa only [fluctuationFactor, ite_eq_left hp] using h
    · simpa only [fluctuationFactor, ite_eq_right hp] using
        (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ => (0 : ℝ)))
  | inr k => exact h

/-- After removing any box and residual Hessians, the quadratic
reference for the allocated fluctuation sector retains a positive
mass. The inherited Wilson terms are separate exact interactions. -/
theorem regionalBoxes_second_lower {β : ℝ} (hβ : 0 < β) (n j : ℕ) (V : Field n)
    (T : Finset (Site 4 n)) (R : Finset (FactorIndex n j)) (A : HistoryTangent n j) :
    let F (t : ℝ) := selectedCost n j β V T R (fun i => expChart ((t • A) i))
    ContDiffAt ℝ 2 F 0 ∧ reserve n j β * coordinateMass A ≤ deriv (deriv F) 0 := by
  intro F
  let u (t : ℝ) (i : NoiseIndex n j) := expChart ((t • A) i)
  have hu (t : ℝ) (i : NoiseIndex n j) : potential (u t i) = 1 - Real.cos (t * ‖A i‖) := by
    change potential (expChart ((t • A) i)) = _
    rw [potential_expChart]
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    rw [show |t| * ‖A i‖ = |t*‖A i‖| by rw [abs_mul, abs_of_nonneg (norm_nonneg _)], Real.cos_abs]
  have hψ (i : NoiseIndex n j) : ContDiff ℝ 2 (fun t : ℝ => potential (u t i)) := by
    simp only [hu]
    fun_prop
  have hm (S : Finset (NoiseIndex n j)) : ContDiff ℝ 2 (fun t : ℝ => massOn potential S (u t)) :=
    ContDiff.sum (fun i _ => hψ i)
  have hf (f : FactorIndex n j) :
      ContDiff ℝ 2 (fun t : ℝ => fluctuationFactor n j β 4 V f (u t)) :=
    contDiff_fluctuationFactor_ray n j β V f A
  have hG (x : Site 4 n) : ContDiff ℝ 2 (fun t : ℝ => historyBoxCost n j β V x (u t)) := by
    unfold historyBoxCost boxCost
    exact (((ContDiff.sum (fun f _ => hf f)).sub
      (contDiff_const.mul (hm _))).add (contDiff_const.mul (hm _))).div_const _
  have hW (f : FactorIndex n j) : ContDiff ℝ 2 (fun t : ℝ => historyResidualFactor n j β V f (u t)) :=
    contDiff_const.mul (hf f)
  have hF : ContDiffAt ℝ 2 F 0 :=
    (((contDiff_const.mul (hm univ)).add (ContDiff.sum (fun x _ => hG x))).add
      (ContDiff.sum (fun f _ => hW f))).contDiffAt
  have hu0 : u 0 = 1 := by funext i; simp [u, expChart_zero]
  have hFu (t : ℝ) : F t = selectedCost n j β V T R (u t) := rfl
  have h0 : F 0 = 0 := by
    simp [hFu, hu0, selectedCost, noisePotential, historyBoxCost, historyResidualFactor, boxCost, massOn,
      residualFactor, fluctuationFactor_one hβ n j V, SU2WilsonAssembly.Periodic.potential_one]
  obtain ⟨hreserve, hbox, hres, _⟩ := fixedCost_regionalBoxes hβ n j V
  have hreserve' : 0 ≤ reserve n j β :=
    (div_nonneg (mul_nonneg hβ.le (inv_nonneg.mpr (confinementFactor_pos
      (by norm_num : (0 : ℝ) < 4) j).le)) (by norm_num)).trans hreserve
  have hle (t : ℝ) : reserve n j β * noisePotential n j (u t) ≤ F t :=
    (le_add_of_nonneg_right (sum_nonneg (fun x (_ : x ∈ T) => hbox x (u t)))).trans
      (le_add_of_nonneg_right (sum_nonneg (fun f (_ : f ∈ R) => hres f (u t))))
  have hmin : IsLocalMin F 0 := Eventually.of_forall (fun t => by
    rw [h0]
    exact (mul_nonneg hreserve' (sum_nonneg (fun _ _ => (potential_bounds _).1))).trans (hle t))
  have hright := tendsto_div_sq_of_contDiffAt hF h0 hmin.deriv_eq_zero
  have hleft : Tendsto (fun t => (t^2)⁻¹ * (reserve n j β * noisePotential n j (u t)))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (reserve n j β * (coordinateMass A / 2))) := by
    simp only [noisePotential, coordinateMass, sum_div, hu]
    have hlim := (tendsto_finsetSum univ (fun i (_ : i ∈ (univ : Finset (NoiseIndex n j))) =>
      SU2WilsonSmallField.tendsto_one_sub_cos_mul_div_square ‖A i‖)).const_mul (reserve n j β)
    refine (hlim.mono_left (nhdsWithin_mono _ (fun t ht => ne_of_gt ht))).congr (fun t => ?_)
    simp only [div_eq_mul_inv, ← sum_mul]
    ring
  have h := le_of_tendsto_of_tendsto' hleft hright (fun t =>
    mul_le_mul_of_nonneg_left (hle t) (inv_nonneg.mpr (sq_nonneg t)))
  refine ⟨hF, ?_⟩
  linarith only [h]

/-- Add back any selected finest plaquettes with their exact action.
Only touched plaquettes in this selection incur a curvature contact. -/
theorem regionalBoxes_second_lower_withPlaquettes {β : ℝ} (hβ : 0 < β) (n j : ℕ) (V : Field n)
    (T : Finset (Site 4 n)) (R : Finset (FactorIndex n j))
    (P : Finset (Plaquette 4 (scaleIndex n (j+1)))) (S : Finset (NoiseIndex n j))
    (A : HistoryTangent n j) (hA : ∀ i ∉ S, A i = 0) {θ : ℝ} (hθ : 0 ≤ θ)
    (hV : ∀ p ∈ P, (∃ i ∈ S, i ∈ fineSupport n j p) →
      ‖quaternion (holonomy (fun i => referenceFamily n V (j+1) (linkAt p i))) - 1‖ ≤ θ) :
    (reserve n j β - 216*β*θ) * coordinateMass A ≤
      deriv (deriv (fun t : ℝ =>
        selectedCost n j β V T R (fun i => expChart ((t • A) i)) +
          β * ∑ p ∈ P, SU2WilsonAssembly.ScaleTwo.plaquetteAction p
            (finestField n j (fixedChart n j V (t • A))))) 0 := by
  obtain ⟨hF, hmass⟩ := regionalBoxes_second_lower hβ n j V T R A
  obtain ⟨hP, hcontact⟩ := fixedChart_plaquetteSum_second_lower_on_support n j V P S A hA hθ hV
  rw [SU2WilsonAveragedNormalizerHessian.deriv_deriv_add_of_contDiffAt hF (contDiffAt_const.mul hP),
    SU2WilsonAveragedSmallFieldHessian.deriv2_const_mul]
  have h := mul_le_mul_of_nonneg_left hcontact hβ.le
  linarith only [hmass, h]

end Wilson

end Mettapedia.QuantumTheory.YangMills.WilsonHistoryRegionalAllocation
