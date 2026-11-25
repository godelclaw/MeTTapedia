import Mettapedia.Combinatorics.PolymerGas.Lattice
import Mettapedia.QuantumTheory.YangMills.WilsonDyadicGeometry

/-!
# Supports in the physical metric for centered Wilson equations

An inverse entry between two current roots is estimated in the parent
metric. A bond between the actual current links incurs an explicit
conversion cost in the circle-sup Steiner weight.
-/

namespace Mettapedia.QuantumTheory.YangMills.WilsonCenterSupport

open Finset
open StrongCouplingCrossing WilsonDyadicGeometry
open Mettapedia.Combinatorics.PolymerGas

private theorem dist_fineCoordinate_le_of_le (n : ℕ) (a b : ZMod (doubleIndex n + 3))
    (hba : b.val ≤ a.val) :
    dist (coordinateCircle (doubleIndex n) a) (coordinateCircle (doubleIndex n) b) ≤
      2 * dist (coordinateCircle n (halfCoordinate n a))
        (coordinateCircle n (halfCoordinate n b)) + 1 := by
  have hab : (halfCoordinate n b).val ≤ (halfCoordinate n a).val := by
    simp only [val_halfCoordinate]
    exact Nat.div_le_div_right hba
  have hL : doubleIndex n + 3 = 2 * (n + 3) := by unfold doubleIndex; omega
  have ha := a.val_lt
  have hb := b.val_lt
  simp only [dist_eq_norm, ← map_sub, norm_coordinateCircle_eq,
    ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub hab, ZMod.val_sub hba, val_halfCoordinate]
  have hmin : min (a.val-b.val) ((doubleIndex n+3)-(a.val-b.val)) ≤
      2 * min (a.val/2-b.val/2) ((n+3)-(a.val/2-b.val/2)) + 1 := by
    rcases le_total (a.val/2-b.val/2) ((n+3)-(a.val/2-b.val/2)) with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by omega)
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (by omega)
  exact_mod_cast hmin

/-- The reverse metric comparison includes both offsets within a cell
and the periodic seam. -/
theorem dist_fineCoordinate_le (n : ℕ) (a b : ZMod (doubleIndex n + 3)) :
    dist (coordinateCircle (doubleIndex n) a) (coordinateCircle (doubleIndex n) b) ≤
      2 * dist (coordinateCircle n (halfCoordinate n a))
        (coordinateCircle n (halfCoordinate n b)) + 1 := by
  rcases le_total b.val a.val with h | h
  · exact dist_fineCoordinate_le_of_le n a b h
  · simpa only [dist_comm] using dist_fineCoordinate_le_of_le n b a h

theorem dist_fineLink_le {d n : ℕ} (l k : Link d (doubleIndex n)) :
    dist l k ≤ 2 * dist (halfLink l) (halfLink k) + 1 := by
  rw [dist_link_eq]
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  refine (dist_fineCoordinate_le n (l.1 i) (k.1 i)).trans ?_
  rw [dist_link_eq]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (dist_le_pi_dist (position (halfLink l)) (position (halfLink k)) i)
    (by norm_num : (0 : ℝ) ≤ 2)) 1

/-- A support anchored at the second endpoint can be attached to the first
by a metric bond. The Steiner weight is measured on the physical links. -/
theorem inverse_bond_support_weight_le {d n : ℕ} (l k : Link d (doubleIndex n))
    (S : Finset (Link d (doubleIndex n))) (hk : k ∈ S) {ε : ℝ} (hε : 0 ≤ ε) :
    Real.exp (ε * (((S ∪ {l,k}).card : ℝ) + treeLength (S ∪ {l,k}))) ≤
      Real.exp (ε * ((S.card : ℝ) + treeLength S)) *
        Real.exp (ε * (3 + 2 * dist (halfLink l) (halfLink k))) := by
  classical
  have hpair : treeLength ({l,k} : Finset (Link d (doubleIndex n))) ≤ dist l k := by
    apply treeLength_le_of_network (T := {l,k}) Subset.rfl
    simpa using TreeNetwork.star l ({k} : Finset (Link d (doubleIndex n)))
  have hint : ¬Disjoint S ({l,k} : Finset (Link d (doubleIndex n))) :=
    fun h => disjoint_left.mp h hk (by simp)
  have hcardPair : ({l,k} : Finset (Link d (doubleIndex n))).card ≤ 2 := by
    calc
      _ ≤ ({k} : Finset (Link d (doubleIndex n))).card + 1 := card_insert_le _ _
      _ = 2 := by simp
  have hcard : ((S ∪ {l,k}).card : ℝ) ≤ (S.card : ℝ) + 2 := by
    have h := card_union_le (s := S) (t := {l,k})
    exact_mod_cast (h.trans (Nat.add_le_add_left hcardPair S.card))
  have htree := (treeLength_union_le hint).trans (add_le_add_right hpair _)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hs : ((S ∪ {l,k}).card : ℝ) + treeLength (S ∪ {l,k}) ≤
      (S.card : ℝ) + treeLength S + (3 + 2 * dist (halfLink l) (halfLink k)) := by
    linarith only [hcard, htree, dist_fineLink_le l k]
  linarith only [mul_le_mul_of_nonneg_left hs hε]

/-- Excess support weight pays both the number of ordered words and the
distance from a term's anchor to a link in its support. -/
theorem support_weight_word_le {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (S : Finset X) {i k : X} (hi : i ∈ S) (hk : k ∈ S)
    {η : ℝ} (hη : 0 < η) (m : ℕ) :
    Real.exp (2*η*((S.card:ℝ) + treeLength S)) * (S.card:ℝ)^m ≤
      (m.factorial:ℝ)/η^m * Real.exp (4*η*((S.card:ℝ) + treeLength S)) *
        Real.exp (-η*dist i k) := by
  have hc : 0 ≤ (S.card:ℝ) := Nat.cast_nonneg _
  have hfactor : 0 < (m.factorial:ℝ) := by positivity
  have hpower : (S.card:ℝ)^m ≤ (m.factorial:ℝ)/η^m * Real.exp (η*S.card) := by
    have h := (div_le_iff₀ hfactor).mp
      (Real.pow_div_factorial_le_exp (η*S.card) (mul_nonneg hη.le hc) m)
    rw [mul_pow] at h
    calc
      _ ≤ ((m.factorial:ℝ) * Real.exp (η*S.card))/η^m :=
        (le_div_iff₀ (pow_pos hη _)).mpr (by simpa only [mul_comm] using h)
      _ = _ := by ring
  have hdist := dist_le_treeLength hi hk
  have hexp : Real.exp (2*η*((S.card:ℝ) + treeLength S)) * Real.exp (η*S.card) ≤
      Real.exp (4*η*((S.card:ℝ) + treeLength S)) * Real.exp (-η*dist i k) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg hη.le hc,
      mul_nonneg hη.le (treeLength_nonneg S),
      mul_le_mul_of_nonneg_left hdist hη.le]
  calc
    _ ≤ Real.exp (2*η*((S.card:ℝ) + treeLength S)) *
        ((m.factorial:ℝ)/η^m * Real.exp (η*S.card)) :=
      mul_le_mul_of_nonneg_left hpower (Real.exp_nonneg _)
    _ = (m.factorial:ℝ)/η^m *
        (Real.exp (2*η*((S.card:ℝ) + treeLength S)) * Real.exp (η*S.card)) := by ring
    _ ≤ _ :=
      (mul_le_mul_of_nonneg_left hexp (div_nonneg hfactor.le (pow_nonneg hη.le _))).trans_eq
        (by ring)

end Mettapedia.QuantumTheory.YangMills.WilsonCenterSupport
