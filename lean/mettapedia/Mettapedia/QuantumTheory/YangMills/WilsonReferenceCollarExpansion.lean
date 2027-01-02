/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonMatchedRegionalNormalization
import Mettapedia.QuantumTheory.YangMills.WilsonMatchedCollar
import Mettapedia.QuantumTheory.YangMills.WilsonKernelCompletion

/-!
# Trial-centered expansion of the marked Wilson reference

Each long pair is measured relative to the same fixed trial on the free
region. A pair disjoint from that region cancels exactly. The full ordered
response bounds retain the cardinality and metric tree length of the
integer paths, including repeated and winding links.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Finset MeasureTheory
open scoped Classical Quaternion InnerProductSpace Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonReferenceCollarExpansion

open Mettapedia.Combinatorics.PolymerGas (treeLength treeLength_union_le)
open StrongCouplingCrossing
open SU2WilsonAveragedBlock (Field)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (quaternion)
open WilsonDyadicGeometry
open WilsonKineticReference WilsonKineticResponse WilsonKineticWinding
open WilsonReferenceTruncation WilsonMatchedRegionalNormalization WilsonOrderedLie
open WilsonKernelOutputResponse (Frame)
open Mettapedia.Analysis.ExponentialLattice (length)

section TrialPairs

private def integerPairPoly {n : ℕ} (p : Plaquette 4 n) (q : Frequency × Frequency) :
    List (List (Factor (Link 4 n))) :=
  mulPoly (chordPoly (integerBasedWord p q.1))
    (starPoly (chordPoly (integerBasedWord p q.2)))

private lemma length_integerPairPoly {n : ℕ} (p : Plaquette 4 n)
    (q : Frequency × Frequency) : (integerPairPoly p q).length = 4 := rfl

private lemma degree_integerPairPoly {n : ℕ} (p : Plaquette 4 n)
    (q : Frequency × Frequency) (w : List (Factor (Link 4 n)))
    (hw : w ∈ integerPairPoly p q) : degree w ≤ windingPairCost q.1 q.2 := by
  have h (k : Frequency) :=
    degree_chordPoly (integerBasedWord p k) (2 * length k + 4) (degree_integerBasedWord p k).le
  have hh := degree_mulPoly (h q.1) (degree_starPoly (h q.2)) w hw
  unfold windingPairCost
  omega

private lemma pair_eq_poly {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool)
    (q : Frequency × Frequency) :
    pair j U p b q =
      ((1/2 : ℝ) * realCoefficient j p.2.1.1 p.2.1.2 b q.1 *
        realCoefficient j p.2.1.1 p.2.1.2 b q.2) * (polyValue U (integerPairPoly p q)).re := by
  simp only [integerPairPoly, pair, term, polyValue_mul, polyValue_star, polyValue_chordPoly,
    wordValue_integerBasedWord, WilsonKineticCompletion.chord, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial]
  rw [Quaternion.inner_def]
  ring

private def trialFactor {ι : Type*} [DecidableEq ι] (S : Finset ι) (v : S → SU2) :
    Factor ι → Factor ι
  | .const q => .const q
  | .link i b => if hi : i ∈ S then
      .const ⟨factorValue (fun _ => v ⟨i, hi⟩) (.link i b),
        norm_factorValue_le _ _⟩ else .link i b

private lemma factorValue_trialFactor {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (v : S → SU2) (U : ι → SU2) (f : Factor ι) :
    factorValue U (trialFactor S v f) = factorValue (Function.updateFinset U S v) f := by
  cases f with
  | const q => rfl
  | link i b =>
    by_cases hi : i ∈ S
    · cases b <;> simp only [trialFactor, Function.updateFinset, dite_eq_left hi, factorValue]
    · cases b <;> simp only [trialFactor, Function.updateFinset, dite_eq_right hi, factorValue]

private lemma degree_trialWord_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (v : S → SU2)
    (w : List (Factor ι)) : degree (w.map (trialFactor S v)) ≤ degree w := by
  induction w with
  | nil => rfl
  | cons f w ih =>
    cases f with
    | const q => exact ih
    | link i b =>
      by_cases hi : i ∈ S
      · simpa only [List.map_cons, trialFactor, dite_eq_left hi, degree] using ih.trans (Nat.le_succ _)
      · simpa only [List.map_cons, trialFactor, dite_eq_right hi, degree] using Nat.succ_le_succ ih

private lemma polyValue_trialPoly {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (v : S → SU2) (U : ι → SU2) (p : List (List (Factor ι))) :
    polyValue U (p.map (List.map (trialFactor S v))) = polyValue (Function.updateFinset U S v) p := by
  have hw (w : List (Factor ι)) :
      wordValue U (w.map (trialFactor S v)) = wordValue (Function.updateFinset U S v) w := by
    induction w with
    | nil => rfl
    | cons f w ih => simp only [List.map_cons, wordValue, factorValue_trialFactor, ih]
  simp only [polyValue, List.map_map, Function.comp_def, hw]

/-- A tail pair with its common trial removed. The trial only changes the
specified physical free links. -/
def trialTailPair {n : ℕ} (j : ℕ) (K : Finset Frequency) (S : Finset (Link 4 n))
    (v : S → SU2) (p : Plaquette 4 n) (b : Bool) (q : Frequency × Frequency)
    (U : Field n) : ℝ :=
  tailPair j K U p b q - tailPair j K (Function.updateFinset U S v) p b q

theorem trialTailPair_depends {n : ℕ} (j : ℕ) (K : Finset Frequency) (S : Finset (Link 4 n))
    (v : S → SU2) (p : Plaquette 4 n) (b : Bool) (q : Frequency × Frequency)
    (U W : Field n) (h : ∀ e ∈ windingPairEdges p q.1 q.2, U e = W e) :
    trialTailPair j K S v p b q U = trialTailPair j K S v p b q W := by
  unfold trialTailPair
  have hv : ∀ e ∈ windingPairEdges p q.1 q.2,
      Function.updateFinset U S v e = Function.updateFinset W S v e := by
    intro e he
    by_cases hs : e ∈ S
    · simp only [Function.updateFinset, dite_eq_left hs]
    · simpa only [Function.updateFinset, dite_eq_right hs] using h e he
  rw [tailPair_depends j K U W p b q h, tailPair_depends j K _ _ p b q hv]

theorem trialTailPair_zero_of_disjoint {n : ℕ} (j : ℕ) (K : Finset Frequency)
    (S : Finset (Link 4 n)) (v : S → SU2) (p : Plaquette 4 n) (b : Bool) (q : Frequency × Frequency)
    (h : Disjoint S (windingPairEdges p q.1 q.2)) :
    trialTailPair j K S v p b q = fun _ => 0 := by
  funext U
  unfold trialTailPair
  rw [tailPair_depends j K U (Function.updateFinset U S v) p b q (by
    intro e he
    simp only [Function.updateFinset, dite_eq_right (fun hs => disjoint_left.mp h hs he)]), sub_self]

theorem trialTailPair_zero_of_mem {n : ℕ} (j : ℕ) (K : Finset Frequency)
    (S : Finset (Link 4 n)) (v : S → SU2) (p : Plaquette 4 n) (b : Bool) (q : Frequency × Frequency)
    (hq : q ∈ K ×ˢ K) :
    trialTailPair j K S v p b q = fun _ => 0 := by
  funext U
  simp only [trialTailPair, tailPair, ite_eq_left hq, sub_self]

/-- The ordered response includes every repeated occurrence of each link
in the two paths. Taking the common trial costs a factor of two. -/
theorem norm_trialTailPair_response_le {n : ℕ} (j : ℕ) (K : Finset Frequency)
    (S : Finset (Link 4 n)) (v : S → SU2) (p : Plaquette 4 n) (b : Bool) (q : Frequency × Frequency)
    (rs : List (Link 4 n × Frame)) (U : Field n) :
    ‖realResponse (trialTailPair j K S v p b q) rs U‖ ≤
      4 * ‖factorCoefficient j p.2.1.1 p.2.1.2 q.1‖ *
        ‖factorCoefficient j p.2.1.1 p.2.1.2 q.2‖ * (windingPairCost q.1 q.2:ℝ)^rs.length := by
  by_cases hq : q ∈ K ×ˢ K
  · rw [trialTailPair_zero_of_mem j K S v p b q hq, realResponse_zero, norm_zero]
    positivity
  · let P := integerPairPoly p q
    let Q := P ++ negPoly (P.map (List.map (trialFactor S v)))
    let c := (1/2 : ℝ) * realCoefficient j p.2.1.1 p.2.1.2 b q.1 *
      realCoefficient j p.2.1.1 p.2.1.2 b q.2
    have he : trialTailPair j K S v p b q = fun X => c * (polyValue X Q).re := by
      funext X
      simp only [trialTailPair, tailPair, ite_eq_right hq, pair_eq_poly, Q, polyValue_append,
        polyValue_neg, polyValue_trialPoly, Quaternion.re_add, Quaternion.re_neg, c, P]
      ring
    have hL : Q.length = 8 := by
      simp only [Q, List.length_append, length_negPoly, List.length_map, P, length_integerPairPoly]
    have hdegree (w : List (Factor (Link 4 n))) (hw : w ∈ Q) :
        degree w ≤ windingPairCost q.1 q.2 := by
      rcases List.mem_append.mp hw with hw | hw
      · exact degree_integerPairPoly p q w hw
      · exact degree_negPoly (fun t ht => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
          exact (degree_trialWord_le S v r).trans (degree_integerPairPoly p q r hr)) w hw
    have hc₁ := abs_realCoefficient_le j p.2.1.1 p.2.1.2 b q.1
    have hc₂ := abs_realCoefficient_le j p.2.1.1 p.2.1.2 b q.2
    rw [he]
    apply (norm_realResponse_polyValue_le Q c rs _ hdegree U).trans
    rw [hL]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp only [c]
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    have hprod := mul_le_mul hc₁ hc₂ (abs_nonneg _) (norm_nonneg _)
    nlinarith only [hprod]

/-- All ordered link words on the declared support, with fields and unit
frames allowed to vary independently for each word. -/
def trialTailResponseMass {n : ℕ} (j : ℕ) (K : Finset Frequency)
    (S : Finset (Link 4 n)) (v : S → SU2) (p : Plaquette 4 n) (b : Bool) (q : Frequency × Frequency)
    (r : ℕ) (frames : (Fin r → Link 4 n) → Fin r → Frame)
    (fields : (Fin r → Link 4 n) → Field n) : ℝ :=
  ∑ es : Fin r → ↥(windingPairEdges p q.1 q.2),
    ‖realResponse (trialTailPair j K S v p b q)
      (List.ofFn (fun i => ((es i).1, frames (fun u => (es u).1) i))) (fields (fun u => (es u).1))‖

lemma trialTailResponseMass_le {n : ℕ} (j : ℕ) (K : Finset Frequency)
    (S : Finset (Link 4 n)) (v : S → SU2) (p : Plaquette 4 n) (b : Bool) (q : Frequency × Frequency)
    (r : ℕ) (frames : (Fin r → Link 4 n) → Fin r → Frame)
    (fields : (Fin r → Link 4 n) → Field n) :
    trialTailResponseMass j K S v p b q r frames fields ≤
      4 * ‖factorCoefficient j p.2.1.1 p.2.1.2 q.1‖ * ‖factorCoefficient j p.2.1.1 p.2.1.2 q.2‖ *
        (windingPairCost q.1 q.2:ℝ)^(2*r) := by
  let C : ℝ := 4 * ‖factorCoefficient j p.2.1.1 p.2.1.2 q.1‖ *
    ‖factorCoefficient j p.2.1.1 p.2.1.2 q.2‖
  let L : ℝ := windingPairCost q.1 q.2
  have hc : ((windingPairEdges p q.1 q.2).card:ℝ) ≤ L := by
    dsimp only [L, windingPairCost]
    exact_mod_cast card_windingPairEdges_le p q.1 q.2
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hc r
  calc
    _ ≤ ∑ _es : Fin r → ↥(windingPairEdges p q.1 q.2), C*L^r := by
      apply sum_le_sum
      intro es _
      simpa only [List.length_ofFn] using norm_trialTailPair_response_le j K S v p b q
        (List.ofFn (fun i => ((es i).1, frames (fun u => (es u).1) i))) (fields (fun u => (es u).1))
    _ = ((windingPairEdges p q.1 q.2).card:ℝ)^r*(C*L^r) := by
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow]
    _ ≤ L^r*(C*L^r) := mul_le_mul_of_nonneg_right hp (by dsimp [C, L]; positivity)
    _ = _ := by rw [show 2*r = r+r by omega, pow_add]; dsimp only [C, L]; ring

theorem trialTailPair_response_zero_of_outside {n : ℕ} (j : ℕ) (K : Finset Frequency)
    (S : Finset (Link 4 n)) (v : S → SU2) (p : Plaquette 4 n) (b : Bool) (q : Frequency × Frequency)
    (rs : List (Link 4 n × Frame)) (hout : ∃ r ∈ rs, r.1 ∉ windingPairEdges p q.1 q.2) :
    realResponse (trialTailPair j K S v p b q) rs = fun _ => 0 :=
  realResponse_zero_of_outside _ _ (trialTailPair_depends j K S v p b q) rs hout

theorem selected_energy_trialTailPairs {n : ℕ} (j : ℕ) (K : Finset Frequency)
    (T : Finset (Plaquette 4 n)) (S : Finset (Link 4 n)) (v : S → SU2) (U : Field n) :
    let D := fun X => integerEnergy j T X - selectedTruncatedEnergy j K T X
    D U - D (Function.updateFinset U S v) =
      ∑ p ∈ T, ∑ b : Bool, ∑' q, trialTailPair j K S v p b q U := by
  intro D
  have hterm (X : Field n) (p : Plaquette 4 n) :
      integerEnergyTerm j X p - truncatedEnergyTerm j K X p =
        ∑ b : Bool, ∑' q, tailPair j K X p b q := by
    simp only [integerEnergyTerm, truncatedEnergyTerm, Fintype.sum_bool, tsum_tailPair]
    ring
  have hD (X : Field n) : D X = ∑ p ∈ T, ∑ b : Bool, ∑' q, tailPair j K X p b q := by
    simp only [D, integerEnergy, selectedTruncatedEnergy, ← sum_sub_distrib, hterm]
  rw [hD, hD, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  exact ((summable_tailPair j K U p b).tsum_sub
    (summable_tailPair j K (Function.updateFinset U S v) p b)).symm

end TrialPairs

section SpatialCharge

/-- An upper envelope for the weighted response of a trial-centered pair.
The exponent `r` is the path-length power before summing over anchors. -/
def trialTailCharge {n : ℕ} (j : ℕ) (K : Finset Frequency)
    (S : Finset (Link 4 n)) (ε : ℝ) (r : ℕ) (p : Plaquette 4 n) (q : Frequency × Frequency) : ℝ :=
  let P := windingPairEdges p q.1 q.2
  if q ∈ K ×ˢ K ∨ Disjoint S P then 0 else
    Real.exp (2*ε*(P.card + treeLength P)) *
      (4 * ‖factorCoefficient j p.2.1.1 p.2.1.2 q.1‖ * ‖factorCoefficient j p.2.1.1 p.2.1.2 q.2‖ *
        (windingPairCost q.1 q.2:ℝ)^r)

lemma trialTailCharge_nonneg {n : ℕ} (j : ℕ) (K : Finset Frequency)
    (S : Finset (Link 4 n)) (ε : ℝ) (r : ℕ) (p : Plaquette 4 n) (q : Frequency × Frequency) :
    0 ≤ trialTailCharge j K S ε r p q := by
  unfold trialTailCharge
  dsimp only
  split_ifs <;> positivity

lemma weighted_trialTailResponseMass_le {n : ℕ} (j : ℕ) (K : Finset Frequency)
    (S : Finset (Link 4 n)) (v : S → SU2) (p : Plaquette 4 n) (b : Bool) (q : Frequency × Frequency)
    (ε : ℝ) (r : ℕ) (frames : (Fin r → Link 4 n) → Fin r → Frame)
    (fields : (Fin r → Link 4 n) → Field n) :
    Real.exp (2*ε*((windingPairEdges p q.1 q.2).card + treeLength (windingPairEdges p q.1 q.2))) *
      trialTailResponseMass j K S v p b q r frames fields ≤ trialTailCharge j K S ε (2*r) p q := by
  unfold trialTailCharge
  dsimp only
  split_ifs with hz
  · have heq : trialTailPair j K S v p b q = fun _ => 0 :=
      hz.elim (trialTailPair_zero_of_mem j K S v p b q) (trialTailPair_zero_of_disjoint j K S v p b q)
    simp only [trialTailResponseMass, heq, realResponse_zero, norm_zero, sum_const_zero, mul_zero, le_refl]
  · exact mul_le_mul_of_nonneg_left (trialTailResponseMass_le j K S v p b q r frames fields)
      (Real.exp_pos _).le

def planeChargeConstant (r : ℕ) : ℝ :=
  4 * integerResponseOrder (r+1) * Real.exp (3*factorDecayRate/16)

lemma planeChargeConstant_pos (r : ℕ) : 0 < planeChargeConstant r := by
  unfold planeChargeConstant
  positivity [integerResponseOrder_pos (r+1)]

private lemma plane_charge_bound {n : ℕ} (j : ℕ) (K : Finset Frequency) (N : ℕ)
    (hK : ∀ k, k ∉ K → N ≤ length k) (S : Finset (Link 4 n))
    (pl : Plane 4) (q : Frequency × Frequency) (r : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ factorDecayRate/1024) :
    (∑ x : Site 4 n, trialTailCharge j K S ε r (x,pl) q) ≤
      (planeChargeConstant r * Real.exp (-tailRate*(N:ℝ)) * (S.card:ℝ)) *
        (weightedCoefficient j pl q.1 * weightedCoefficient j pl q.2) := by
  by_cases hq : q ∈ K ×ˢ K
  · simp only [trialTailCharge, hq, true_or, ite_true, sum_const_zero]
    unfold weightedCoefficient
    positivity [planeChargeConstant_pos r]
  let L : ℝ := windingPairCost q.1 q.2
  let C : ℝ := 4 * ‖factorCoefficient j pl.1.1 pl.1.2 q.1‖ *
    ‖factorCoefficient j pl.1.1 pl.1.2 q.2‖
  let A : ℝ := Real.exp (4*ε*L) * (C*L^r)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hA : 0 ≤ A := by dsimp [A, C, L]; positivity
  have hp (x : Site 4 n) : trialTailCharge j K S ε r (x,pl) q ≤
      ∑ e ∈ S, (if e ∈ windingPairEdges (x,pl) q.1 q.2 then (1:ℝ) else 0) * A := by
    by_cases hd : Disjoint S (windingPairEdges (x,pl) q.1 q.2)
    · simp only [trialTailCharge, hd, or_true, ite_true]
      apply sum_nonneg
      intro e _
      split_ifs <;> simp [hA]
    · obtain ⟨e, he, heP⟩ := not_disjoint_iff.mp hd
      have hx : trialTailCharge j K S ε r (x,pl) q ≤ A := by
        simp only [trialTailCharge, hq, hd, or_false, ite_false]
        exact mul_le_mul_of_nonneg_right (windingPair_weight_le (x,pl) q.1 q.2 hε0)
          (mul_nonneg hC (pow_nonneg (Nat.cast_nonneg _) _))
      apply hx.trans
      simpa only [ite_eq_left heP, one_mul] using
        single_le_sum (f := fun e => (if e ∈ windingPairEdges (x,pl) q.1 q.2 then (1:ℝ) else 0)*A)
          (fun e _ => by split_ifs <;> simp [hA]) he
  have hs : (∑ x : Site 4 n, trialTailCharge j K S ε r (x,pl) q) ≤ (S.card:ℝ)*(L*A) := by
    calc
      _ ≤ ∑ x : Site 4 n, ∑ e ∈ S, (if e ∈ windingPairEdges (x,pl) q.1 q.2 then (1:ℝ) else 0)*A :=
        sum_le_sum (fun x _ => hp x)
      _ = ∑ e ∈ S, (∑ x : Site 4 n, if e ∈ windingPairEdges (x,pl) q.1 q.2 then (1:ℝ) else 0)*A := by
        rw [sum_comm]
        simp only [sum_mul]
      _ ≤ ∑ _e ∈ S, L*A := sum_le_sum (fun e _ =>
        mul_le_mul_of_nonneg_right (windingPair_translation_count pl q.1 q.2 e) hA)
      _ = _ := by simp only [sum_const, nsmul_eq_mul]
  have hpow : Real.exp (4*ε*L)*L^(r+1) ≤
      integerResponseOrder (r+1)*Real.exp (3*factorDecayRate/16)*
        Real.exp (-tailRate*(N:ℝ))*
          (Real.exp ((factorDecayRate/8)*(length q.1:ℝ))*Real.exp ((factorDecayRate/8)*(length q.2:ℝ))) := by
    by_cases h1 : q.1 ∈ K
    · have h2 : q.2 ∉ K := fun h2 => hq (mem_product.mpr ⟨h1,h2⟩)
      exact windingPairCost_weighted_tail q.1 q.2 (r+1) N hε (hK _ h2)
    · have he : windingPairCost q.2 q.1 = windingPairCost q.1 q.2 := by unfold windingPairCost; omega
      have hh := windingPairCost_weighted_tail q.2 q.1 (r+1) N hε (hK _ h1)
      rw [he, mul_comm (Real.exp ((factorDecayRate/8)*(length q.2:ℝ)))] at hh
      exact hh
  apply hs.trans
  calc
    (S.card:ℝ)*(L*A) = ((S.card:ℝ)*C)*(Real.exp (4*ε*L)*L^(r+1)) := by
      dsimp only [A]
      rw [pow_succ]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hpow (mul_nonneg (Nat.cast_nonneg _) hC)).trans_eq (by
      unfold planeChargeConstant weightedCoefficient
      dsimp only [C]
      ring)

/-- The charged pair sum is summable on every plane, with an exact bound
linear in the free region size and exponential in the cutoff. -/
theorem tsum_trialTailCharge_le {n : ℕ} (j : ℕ) (K : Finset Frequency) (N : ℕ)
    (hK : ∀ k, k ∉ K → N ≤ length k) (S : Finset (Link 4 n))
    (pl : Plane 4) (r : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ factorDecayRate/1024) :
    Summable (fun q => ∑ x : Site 4 n, trialTailCharge j K S ε r (x,pl) q) ∧
      (∑' q, ∑ x : Site 4 n, trialTailCharge j K S ε r (x,pl) q) ≤
        planeChargeConstant r * coefficientBudget^2 * Real.exp (-tailRate*(N:ℝ)) * S.card := by
  let a := weightedCoefficient j pl
  have ha : Summable a := summable_factorCoefficient_weighted j pl.1.1 pl.1.2
  have ha0 (k) : 0 ≤ a k := by dsimp [a, weightedCoefficient]; positivity
  let C := planeChargeConstant r * Real.exp (-tailRate*(N:ℝ)) * (S.card:ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity [planeChargeConstant_pos r]
  have hp := ha.mul_of_nonneg ha ha0 ha0
  have hs := hp.mul_left C
  have hbound := fun q => plane_charge_bound j K N hK S pl q r hε0 hε
  have hg := Summable.of_nonneg_of_le
    (fun q => sum_nonneg (fun x _ => trialTailCharge_nonneg j K S ε r (x,pl) q)) hbound hs
  refine ⟨hg, ?_⟩
  calc
    _ ≤ ∑' q : Frequency × Frequency, C*(a q.1*a q.2) :=
      Summable.tsum_le_tsum hbound hg hs
    _ = C*(∑' k, a k)^2 := by rw [tsum_mul_left, ← ha.tsum_mul_tsum ha hp, pow_two]
    _ ≤ C*coefficientBudget^2 := mul_le_mul_of_nonneg_left
      (by simpa only [pow_two] using (mul_self_le_mul_self (tsum_nonneg ha0)
        (tsum_factorCoefficient_weighted_le j pl.1.1 pl.1.2))) hC
    _ = _ := by dsimp only [C]; ring

end SpatialCharge

section Normalization

open WilsonBlockElimination (expectation partition_pos)
open WilsonMatchedCollar (matchedDensity)

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- The relative exponential at the same regional trial used for matching. -/
def trialExponentialIncrement (H : C(X, ℝ)) (v : X) : C(X, ℝ) :=
  ⟨fun u => Real.exp (H u - H v) - 1,
    (Real.continuous_exp.comp (H.continuous.sub continuous_const)).sub continuous_const⟩

theorem trial_partition_factor (R R₀ H : C(X, ℝ)) (hR₀ : ∀ x, 0 < R₀ x)
    (v : X) (hR : ∀ x, R x = R₀ x * Real.exp (H x)) :
    (∫ x, R x ∂μ) = Real.exp (H v) * (∫ x, R₀ x ∂μ) *
      (1 + expectation μ R₀ (trialExponentialIncrement H v)) := by
  let F := trialExponentialIncrement H v
  have hZ := (partition_pos μ R₀ hR₀).ne'
  have hI := CompactTransferGap.IntegralKernel.integrable_continuous_fun μ R₀.continuous
  have hIF : Integrable (fun x => R₀ x * F x) μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (R₀.continuous.mul F.continuous)
  have hp : (fun x => R x) = fun x => Real.exp (H v) * (R₀ x + R₀ x * F x) := by
    funext x
    rw [hR x]
    change R₀ x * Real.exp (H x) =
      Real.exp (H v) * (R₀ x + R₀ x * (Real.exp (H x - H v) - 1))
    rw [Real.exp_sub]
    field_simp [(Real.exp_pos (H v)).ne']
    ring
  rw [hp, integral_const_mul, integral_add hI hIF]
  change _ = Real.exp (H v) * (∫ x, R₀ x ∂μ) * (1 + (∫ x, R₀ x * F x ∂μ) / _)
  field_simp [hZ]

/-- The exact relative inverse reference partition. The exponential
evaluated at the trial cancels between the numerator and partition. -/
theorem trial_reference_ratio_eq (R R₀ H : C(X, ℝ)) (hR₀ : ∀ x, 0 < R₀ x)
    (v : X) (hR : ∀ x, R x = R₀ x * Real.exp (H x)) :
    R v / (∫ x, R x ∂μ) =
      (R₀ v / (∫ x, R₀ x ∂μ)) * (1 + expectation μ R₀ (trialExponentialIncrement H v))⁻¹ := by
  rw [trial_partition_factor μ R R₀ H hR₀ v hR, hR v, mul_comm (R₀ v), mul_assoc,
    mul_div_mul_left _ _ (Real.exp_pos _).ne', div_mul_eq_div_div, div_eq_mul_inv]

theorem hasSum_trial_reference_ratio (R R₀ H : C(X, ℝ)) (hR₀ : ∀ x, 0 < R₀ x)
    (v : X) (hR : ∀ x, R x = R₀ x * Real.exp (H x))
    (hsmall : ‖expectation μ R₀ (trialExponentialIncrement H v)‖ < 1) :
    HasSum (fun m : ℕ => (R₀ v / (∫ x, R₀ x ∂μ)) *
      (-expectation μ R₀ (trialExponentialIncrement H v))^m) (R v / (∫ x, R x ∂μ)) := by
  rw [trial_reference_ratio_eq μ R R₀ H hR₀ v hR]
  have hn : ‖-expectation μ R₀ (trialExponentialIncrement H v)‖ < 1 := by
    rwa [norm_neg]
  simpa only [tsum_geometric_of_norm_lt_one hn, sub_neg_eq_add] using
    (summable_geometric_of_norm_lt_one hn).hasSum.mul_left (R₀ v / (∫ x, R₀ x ∂μ))

/-- Exact cutoff correction of the matched bad density. The actual
incoming factor can be shared unchanged by the two numerator weights. -/
theorem matchedDensity_trial_factor (A A₀ R R₀ H J B : C(X, ℝ))
    (hR₀ : ∀ x, 0 < R₀ x)
    (hA : ∀ x, A x = A₀ x * Real.exp (J x)) (hR : ∀ x, R x = R₀ x * Real.exp (H x))
    (v u : X) :
    matchedDensity μ A R v B u = matchedDensity μ A₀ R₀ v B u * Real.exp (J u - J v) *
      (1 + expectation μ R₀ (trialExponentialIncrement H v))⁻¹ := by
  change A u * B u / ((∫ x, R x ∂μ) * (A v / R v)) =
    A₀ u * B u / ((∫ x, R₀ x ∂μ) * (A₀ v / R₀ v)) * Real.exp (J u - J v) * _
  have hfactor (a z d c : ℝ) : a / (z * (d / c)) = (a / d) * (c / z) := by
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  rw [hfactor, hfactor, trial_reference_ratio_eq μ R R₀ H hR₀ v hR, hA u, hA v, Real.exp_sub]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

open WilsonReferenceBoundaryLocality (boltzmann boltzmann_pos conditionalEnergy)

/-- Both numerator and denominator use the same full outgoing kernel.
The cutoff correction is at the level of the two selected reference energies. -/
theorem marked_reference_trial_ratio_eq (n j k : ℕ) (K : Finset Frequency)
    (β s t : ℝ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (S : Finset (Link 4 (doubleIndex n))) (ξ : Field (doubleIndex n)) (v : S → SU2) :
    let F := markedReferenceCost n j k β s t V T S ξ
    let G := truncatedMarkedReferenceCost n j k K β s t V T S ξ
    let R := boltzmann 1 F
    let R₀ := boltzmann 1 G
    R v / (∫ x, R x) =
      (R₀ v / (∫ x, R₀ x)) * (1 + expectation volume R₀ (trialExponentialIncrement (G - F) v))⁻¹ := by
  intro F G R R₀
  apply trial_reference_ratio_eq volume R R₀ (G-F) (boltzmann_pos 1 G) v
  intro u
  change Real.exp (-1 * F u) = Real.exp (-1 * G u) * Real.exp (G u - F u)
  rw [← Real.exp_add]
  congr 1
  ring

theorem marked_reference_trial_cost_eq (n j k : ℕ) (K : Finset Frequency)
    (β s t : ℝ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (S : Finset (Link 4 (doubleIndex n))) (ξ : Field (doubleIndex n)) (u v : S → SU2) :
    let H := truncatedMarkedReferenceCost n j k K β s t V T S ξ - markedReferenceCost n j k β s t V T S ξ
    let U := Function.updateFinset ξ S u
    H u - H v =
      -β * (∑ p : Plaquette 4 (doubleIndex n), ∑ b : Bool,
        ∑' q, trialTailPair j K S v p b q U) +
      t*β * (∑ p ∈ T, ∑ b : Bool, ∑' q, trialTailPair k K S v p b q U) := by
  intro H U
  have hv : Function.updateFinset U S v = Function.updateFinset ξ S v :=
    Function.updateFinset_updateFinset_of_subset (Subset.rfl : S ⊆ S) ξ u v
  rw [← selected_energy_trialTailPairs j K univ S v U, ← selected_energy_trialTailPairs k K T S v U]
  simp only [selectedTruncatedEnergy_univ, hv, H, U, markedReferenceCost, truncatedMarkedReferenceCost,
    ContinuousMap.sub_apply, ContinuousMap.coe_mk, conditionalEnergy, truncatedConditionalEnergy]
  ring

end Normalization

section Core

variable {ι : Type*}

private lemma subset_foldr_union (C : Finset ι) (supports : List (Finset ι)) :
    C ⊆ supports.foldr (· ∪ ·) C := by
  induction supports with
  | nil => exact Subset.rfl
  | cons P supports ih => exact ih.trans subset_union_right

/-- A product of terms each meeting the core pays the weight of the
core once. The weight uses actual finite supports and Steiner length. -/
theorem joined_support_weight_le [PseudoMetricSpace ι] (C : Finset ι) (supports : List (Finset ι))
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ P ∈ supports, ¬Disjoint C P) :
    let W := fun P : Finset ι => Real.exp (2*ε*(P.card + treeLength P))
    W (supports.foldr (· ∪ ·) C) ≤ W C * (supports.map W).prod := by
  intro W
  induction supports with
  | nil => simp
  | cons P supports ih =>
    let T := supports.foldr (· ∪ ·) C
    have hn : ¬Disjoint P T := fun hd =>
      h P List.mem_cons_self (hd.symm.mono_left (subset_foldr_union C supports))
    have hcard : (((P ∪ T).card:ℕ):ℝ) ≤ (P.card:ℝ) + T.card := by
      exact_mod_cast card_union_le (s := P) (t := T)
    have htree := treeLength_union_le hn
    have hmul : W (P ∪ T) ≤ W P * W T := by
      dsimp only [W]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hz := mul_le_mul_of_nonneg_left (add_le_add hcard htree) (show 0 ≤ 2*ε by positivity)
      linarith only [hz]
    have hi : W T ≤ W C * (supports.map W).prod :=
      ih (fun Q hQ => h Q (List.mem_cons_of_mem P hQ))
    change W (P ∪ T) ≤ W C * (W P * (supports.map W).prod)
    exact hmul.trans ((mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le).trans_eq (by ring))

end Core

section Incoming

open SU2WilsonAveragedBlock (density coarseDensity conditionalLaw)
open SU2WilsonAveragedKernel (rho pairing weight)
open SU2WilsonAveragedPaths (mean continuous_mean)

/-- A change of the retained links gives an insertion involving just
their implementing path means. The kernel normalizers cancel at every
fine field, also when a path mean is zero. -/
def trialKernelMark (n : ℕ) (s : ℝ) (S : Finset (Link 4 n))
    (U U₀ : Field n) : C(Field (doubleIndex n), ℝ) :=
  ⟨fun Y => Real.exp (s * ∑ e ∈ S, (pairing (U e) (mean Y e) - pairing (U₀ e) (mean Y e))), by
    have hc (v : SU2) (e : Link 4 n) :
        Continuous (fun Y : Field (doubleIndex n) => pairing v (mean Y e)) := by
      have h := (show Continuous (fun _ : Field (doubleIndex n) => quaternion v) from
        continuous_const).inner (continuous_mean e) (𝕜 := ℝ)
      exact h
    have hs : Continuous (fun Y : Field (doubleIndex n) =>
        ∑ e ∈ S, (pairing (U e) (mean Y e) - pairing (U₀ e) (mean Y e))) :=
      continuous_finsetSum _ (fun e _ => (hc (U e) e).sub (hc (U₀ e) e))
    exact (hs.const_mul s).rexp⟩

theorem trialKernelMark_depends (n : ℕ) (s : ℝ) (S : Finset (Link 4 n)) (U U₀ : Field n)
    (Y Z : Field (doubleIndex n))
    (h : ∀ e ∈ S.biUnion (WilsonKernelCompletion.pathSupport n), Y e = Z e) :
    trialKernelMark n s S U U₀ Y = trialKernelMark n s S U U₀ Z := by
  have hm (l : Link 4 n) (hl : l ∈ S) : mean Y l = mean Z l := by
    unfold mean
    apply congrArg ((1/16:ℝ) • ·)
    apply sum_congr rfl
    intro b _
    exact WilsonKernelCompletion.pathSupport_depends n l Y Z
      (fun e he => h e (mem_biUnion.mpr ⟨l, hl, he⟩)) b
  have hz : (∑ l ∈ S, (pairing (U l) (mean Y l) - pairing (U₀ l) (mean Y l))) =
      ∑ l ∈ S, (pairing (U l) (mean Z l) - pairing (U₀ l) (mean Z l)) :=
    sum_congr rfl (fun l hl => by rw [hm l hl])
  exact congrArg (fun x => Real.exp (s*x)) hz

theorem density_mul_trialKernelMark (n : ℕ) (s : ℝ) (S : Finset (Link 4 n))
    (U U₀ : Field n) (h : ∀ e, e ∉ S → U e = U₀ e) (Y : Field (doubleIndex n)) :
    density n s (U₀,Y) * trialKernelMark n s S U U₀ Y = density n s (U,Y) := by
  let G := fun e => Real.exp (s * (pairing (U e) (mean Y e) - pairing (U₀ e) (mean Y e)))
  change (∏ e : Link 4 n, rho s (mean Y e) (U₀ e)) *
    Real.exp (s * ∑ e ∈ S, (pairing (U e) (mean Y e) - pairing (U₀ e) (mean Y e))) =
      ∏ e : Link 4 n, rho s (mean Y e) (U e)
  rw [mul_sum, Real.exp_sum]
  change _ * (∏ e ∈ S, G e) = _
  rw [← Finset.prod_ite_mem_eq S G, ← prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  by_cases he : e ∈ S
  · simp only [he, ite_true, G, rho, weight, ContinuousMap.coe_mk]
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    have hx : s * pairing (U₀ e) (mean Y e) +
        s * (pairing (U e) (mean Y e) - pairing (U₀ e) (mean Y e)) =
          s * pairing (U e) (mean Y e) := by ring
    rw [hx]
  · simp only [he, ite_false, mul_one, h e he]

/-- Exact incoming Wilson ratio as a conditional expectation under the
older law at the trial field. Locality of the insertion is pointwise in
the older field. The retained trial remains in its conditional law. -/
theorem coarseDensity_trial_ratio_eq (n : ℕ) (s : ℝ)
    (W : C(Field (doubleIndex n), ℝ)) (hW : ∀ Y, 0 < W Y)
    (S : Finset (Link 4 n)) (U U₀ : Field n) (h : ∀ e, e ∉ S → U e = U₀ e) :
    coarseDensity n s W U / coarseDensity n s W U₀ =
      ∫ Y, trialKernelMark n s S U U₀ Y ∂conditionalLaw n s W U₀ := by
  rw [conditionalLaw, WilsonBlockElimination.integral_normalizedLaw _ _
    (fun Y => WilsonKernelTransport.joint_pos volume (SU2WilsonAveragedBlock.kernel n s) W hW (U₀,Y))]
  change (∫ Y, W Y * density n s (U,Y)) / (∫ Y, W Y * density n s (U₀,Y)) =
    (∫ Y, (W Y * density n s (U₀,Y)) * trialKernelMark n s S U U₀ Y) /
      (∫ Y, W Y * density n s (U₀,Y))
  apply congrArg (fun x => x / (∫ Y, W Y * density n s (U₀,Y)))
  apply integral_congr_ae
  exact ae_of_all volume fun Y => by
    change W Y * density n s (U,Y) = (W Y * density n s (U₀,Y)) * trialKernelMark n s S U U₀ Y
    rw [mul_assoc, density_mul_trialKernelMark n s S U U₀ h Y]

end Incoming

end Mettapedia.QuantumTheory.YangMills.WilsonReferenceCollarExpansion
