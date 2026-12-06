/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonKernelConditionalCoercivity

/-!
# Squared path-read weights of an incoming Wilson score

In rooted coordinates, each of the sixteen paths in one averaged kernel
row is an ordered pair of parallel links. The eight middle links occur
twice. The eight first and eight last links occur once each. The same
count holds across a periodic seam.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonIncomingScoreSupport

open StrongCouplingCrossing WilsonDyadicGeometry MaxwellAveragedBlock
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedRegional (meanEdges meanSupport rootSupport mem_rootSupport
  card_rootSupport_le rootLink)
open WilsonBlockGauge (IsTree isTree_first not_isTree_second)
open WilsonMaxwellBlock (parity)
open SU2WilsonAveragedRooted (sum_cells_pair)
open WilsonKernelConditionalCoercivity (pairLinear pairLinear_norm)

/-- Axial position and transverse cell coordinates of a path read. -/
abbrev Slot := Fin 3 × Cell 3

private def offset (μ : Fin 4) (p : Slot) (i : Fin 4) : ℕ :=
  Fin.insertNth (α := fun _ => ℕ) μ p.1.val (fun j => (p.2 j).val) i

private lemma offset_lt (μ : Fin 4) (p : Slot) (i : Fin 4) : offset μ p i < 3 := by
  induction i using μ.succAboveCases
  · simp [offset]
  · next j => simpa [offset] using (p.2 j).isLt.trans (by decide : 2 < 3)

/-- The distinct links occurring in one kernel row. -/
def slotLink (n : ℕ) (l : Link 4 n) (p : Slot) : Link 4 (doubleIndex n) :=
  (fun i => doubleCoordinate n (l.1 i) + (offset l.2 p i : ZMod (doubleIndex n + 3)), l.2)

lemma slotLink_injective (n : ℕ) (l : Link 4 n) : Function.Injective (slotLink n l) := by
  intro p q h
  have hoff (i : Fin 4) : offset l.2 p i = offset l.2 q i := by
    have hc := add_left_cancel (congrArg (fun e : Link 4 (doubleIndex n) => e.1 i) h :
      doubleCoordinate n (l.1 i) + (offset l.2 p i : ZMod (doubleIndex n + 3)) =
        doubleCoordinate n (l.1 i) + (offset l.2 q i : ZMod (doubleIndex n + 3)))
    have hv := congrArg ZMod.val hc
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt ((offset_lt l.2 p i).trans_le (by unfold doubleIndex; omega)),
      Nat.mod_eq_of_lt ((offset_lt l.2 q i).trans_le (by unfold doubleIndex; omega))] at hv
    exact hv
  apply Prod.ext
  · apply Fin.ext
    simpa [offset] using hoff l.2
  · funext j
    apply Fin.ext
    simpa [offset] using hoff (l.2.succAbove j)

private def cellBits (μ : Fin 4) : Fin 2 × Cell 3 ≃ Cell 4 :=
  Fin.insertNthEquiv (fun _ => Fin 2) μ

private lemma first_slot (n : ℕ) (l : Link 4 n) (a : Fin 2) (δ : Cell 3) :
    (cellPoint l.1 (cellBits l.2 (a, δ)), l.2) = slotLink n l (a.castSucc, δ) := by
  refine Prod.ext ?_ rfl
  funext i
  induction i using l.2.succAboveCases <;>
    simp [slotLink, offset, cellBits, cellPoint, doubleSite, cellOffset, Pi.add_apply]

private lemma second_slot (n : ℕ) (l : Link 4 n) (a : Fin 2) (δ : Cell 3) :
    (cellPoint l.1 (cellBits l.2 (a, δ)) + step l.2, l.2) =
      slotLink n l (a.succ, δ) := by
  refine Prod.ext ?_ rfl
  funext i
  induction i using l.2.succAboveCases
  · simp [slotLink, offset, cellBits, cellPoint, doubleSite, cellOffset, Pi.add_apply,
      step, Nat.cast_succ, add_assoc]
  · simp [slotLink, offset, cellBits, cellPoint, doubleSite, cellOffset, Pi.add_apply,
      step, Fin.succAbove_ne]

lemma meanEdges_eq_image (n : ℕ) (l : Link 4 n) :
    meanEdges n l = univ.image (slotLink n l) := by
  ext e
  constructor
  · intro he
    obtain ⟨ε, _, he⟩ := mem_biUnion.mp he
    obtain ⟨⟨a, δ⟩, rfl⟩ := (cellBits l.2).surjective ε
    simp only [mem_insert, mem_singleton, first_slot, second_slot] at he
    rcases he with rfl | rfl
    · exact mem_image_of_mem _ (mem_univ (a.castSucc, δ))
    · exact mem_image_of_mem _ (mem_univ (a.succ, δ))
  · intro he
    obtain ⟨⟨a, δ⟩, _, rfl⟩ := mem_image.mp he
    fin_cases a
    · refine mem_biUnion.mpr ⟨cellBits l.2 ((0 : Fin 2), δ), mem_univ _, ?_⟩
      exact mem_insert.mpr (Or.inl (first_slot n l 0 δ).symm)
    · refine mem_biUnion.mpr ⟨cellBits l.2 ((1 : Fin 2), δ), mem_univ _, ?_⟩
      exact mem_insert.mpr (Or.inl (first_slot n l 1 δ).symm)
    · refine mem_biUnion.mpr ⟨cellBits l.2 ((1 : Fin 2), δ), mem_univ _, ?_⟩
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr (second_slot n l 1 δ).symm))

theorem card_meanEdges (n : ℕ) (l : Link 4 n) : (meanEdges n l).card = 24 := by
  rw [meanEdges_eq_image, card_image_of_injective _ (slotLink_injective n l)]
  norm_num [Cell]

theorem card_meanSupport_le (n : ℕ) (l : Link 4 n) : (meanSupport n l).card ≤ 24 := by
  exact (card_biUnion_le_card_mul _ _ 1 (fun e _ => card_rootSupport_le n e)).trans
    (by simp [card_meanEdges])

private lemma slot_parity (n : ℕ) (l : Link 4 n) (p : Slot) :
    (parity (slotLink n l p).1 l.2).val = p.1.val % 2 := by
  have ha : p.1.val < doubleIndex n + 3 := p.1.isLt.trans_le (by unfold doubleIndex; omega)
  have heven : 2 ∣ doubleIndex n + 3 := ⟨n+3, by unfold doubleIndex; omega⟩
  change (doubleCoordinate n (l.1 l.2) +
    (offset l.2 p l.2 : ZMod (doubleIndex n + 3))).val % 2 = p.1.val % 2
  simp only [offset, Fin.insertNth_apply_same]
  rw [ZMod.val_add, val_doubleCoordinate, ZMod.val_natCast, Nat.mod_eq_of_lt ha,
    Nat.mod_mod_of_dvd _ heven]
  omega

lemma last_slot_tree_iff (n : ℕ) (x : Site 4 n) (p : Slot) :
    IsTree (slotLink n (x, Fin.last 3) p) ↔ p.1 ≠ 1 := by
  have hpt : parity (slotLink n (x, Fin.last 3) p).1 (Fin.last 3) = 0 ↔
      p.1.val % 2 = 0 := by
    rw [Fin.ext_iff, slot_parity]
    rfl
  change (parity (slotLink n (x, Fin.last 3) p).1 (Fin.last 3) = 0 ∧
    ∀ ν : Fin 4, Fin.last 3 < ν → _) ↔ _
  have hlast (ν : Fin 4) (hν : Fin.last 3 < ν) : False := by
    have hlt : 3 < ν.val := hν
    have hbound := ν.isLt
    omega
  constructor
  · intro h hp
    have hz := hpt.mp h.1
    simp [hp] at hz
  · intro h
    refine ⟨hpt.mpr ?_, fun ν hν => (hlast ν hν).elim⟩
    have hne : p.1.val ≠ 1 := fun hv => h (Fin.ext hv)
    have hlt := p.1.isLt
    omega

private lemma exists_rootLink_iff (n : ℕ) (e : Link 4 (doubleIndex n)) :
    (∃ i, rootLink n i = e) ↔ ¬IsTree e := by
  obtain ⟨q, rfl⟩ := (blockIndexEquiv 4 n).surjective e
  rcases q with (a|a)|a
  · have ht := isTree_first a
    refine iff_of_false ?_ (by simpa only [blockIndexEquiv_first, not_not] using ht)
    rintro ⟨i, hi⟩
    have hh := (blockIndexEquiv 4 n).injective hi
    cases i <;> cases hh
  · refine iff_of_true ⟨Sum.inl a, rfl⟩ ?_
    simpa only [blockIndexEquiv_second] using not_isTree_second a
  · change (∃ i, rootLink n i = a.val) ↔ ¬IsTree a.val
    constructor
    · rintro ⟨i, hi⟩
      change rootLink n i = blockIndexEquiv 4 n (.inr a) at hi
      have hh := (blockIndexEquiv 4 n).injective hi
      rcases i with l|⟨b,hb⟩
      · cases hh
      · obtain rfl : b = a := Sum.inr.inj hh
        exact hb
    · intro ha
      exact ⟨Sum.inr ⟨a, ha⟩, rfl⟩

/-- In the last direction exactly the eight middle links are free. -/
theorem card_last_meanSupport (n : ℕ) (x : Site 4 n) :
    (meanSupport n (x, Fin.last 3)).card = 8 := by
  let l : Link 4 n := (x, Fin.last 3)
  have he :
      (meanSupport n l).image (rootLink n) =
        univ.image (fun δ : Cell 3 => slotLink n l (1, δ)) := by
    ext e
    rw [mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨e, he, hir⟩ := mem_biUnion.mp hi
      have hre := (mem_rootSupport n e i).mp hir
      subst e
      have ht := (exists_rootLink_iff n (rootLink n i)).mp ⟨i, rfl⟩
      rw [meanEdges_eq_image] at he
      obtain ⟨⟨a, δ⟩, _, ha⟩ := mem_image.mp he
      rw [← ha, last_slot_tree_iff] at ht
      obtain rfl : a = 1 := not_not.mp ht
      exact mem_image.mpr ⟨δ, mem_univ _, ha⟩
    · intro he
      obtain ⟨δ, _, rfl⟩ := mem_image.mp he
      have hn : ¬IsTree (slotLink n l (1, δ)) := by
        change ¬IsTree (slotLink n (x, Fin.last 3) (1, δ))
        rw [last_slot_tree_iff]
        exact not_not_intro rfl
      obtain ⟨i, hi⟩ := (exists_rootLink_iff n _).mpr hn
      refine ⟨i, mem_biUnion.mpr ⟨_, ?_, (mem_rootSupport _ _ _).mpr hi⟩, hi⟩
      rw [meanEdges_eq_image]
      exact mem_image_of_mem _ (mem_univ (1, δ))
  change (meanSupport n l).card = 8
  rw [← card_image_of_injective _ (SU2WilsonAveragedRegional.rootLink_injective n), he,
    card_image_of_injective _ (fun a b hab => congrArg Prod.snd ((slotLink_injective n l) hab))]
  norm_num [Cell]

/-- A middle link has two reads of weight (1/16) each. -/
def slotWeight (a : Fin 3) : ℝ := if a = 1 then 1/8 else 1/16

lemma slotWeight_nonneg (a : Fin 3) : 0 ≤ slotWeight a := by
  unfold slotWeight
  split <;> norm_num

theorem slotWeight_sum : (∑ p : Slot, slotWeight p.1) = 2 := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  norm_num [slotWeight, Cell, show (2 : Fin 3) ≠ 1 by decide]

theorem slotWeight_square_sum : (∑ p : Slot, slotWeight p.1 ^ 2) = 3/16 := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  norm_num [slotWeight, Cell, show (2 : Fin 3) ≠ 1 by decide]

theorem sum_path_reads (n : ℕ) (l : Link 4 n) (f : Link 4 (doubleIndex n) → ℝ) :
    (1/16:ℝ) * (∑ ε : Cell 4, (f (cellPoint l.1 ε, l.2) +
      f (cellPoint l.1 ε + step l.2, l.2))) =
      ∑ p : Slot, slotWeight p.1 * f (slotLink n l p) := by
  rw [← (cellBits l.2).sum_comp (fun ε => f (cellPoint l.1 ε, l.2) +
    f (cellPoint l.1 ε + step l.2, l.2))]
  simp only [Fintype.sum_prod_type, first_slot, second_slot]
  rw [sum_comm (s := (univ : Finset (Fin 2))), sum_comm (s := (univ : Finset (Fin 3))), mul_sum]
  apply sum_congr rfl
  intro δ _
  rw [Fin.sum_univ_two, Fin.sum_univ_three]
  norm_num [slotWeight, show (2 : Fin 3) ≠ 1 by decide]
  ring

theorem pairLinear_sq_le (n : ℕ) (W : Field (doubleIndex n))
    (H : Link 4 (doubleIndex n) → ℍ) (l : Link 4 n) :
    ‖pairLinear n W H l‖ ^ 2 ≤ (3/16:ℝ) * ∑ e ∈ meanEdges n l, ‖H e‖ ^ 2 := by
  have h := pairLinear_norm n W H l
  rw [sum_path_reads n l (fun e => ‖H e‖)] at h
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hc := sum_mul_sq_le_sq_mul_sq (univ : Finset Slot) (fun p => slotWeight p.1)
    (fun p => ‖H (slotLink n l p)‖)
  rw [slotWeight_square_sum] at hc
  refine hsq.trans (hc.trans_eq ?_)
  rw [meanEdges_eq_image, sum_image (slotLink_injective n l).injOn]

/-- The full incoming derivative sends squared link mass to at most
one quarter of that mass, uniformly over all fine fields. -/
theorem sum_pairLinear_sq_le (n : ℕ) (W : Field (doubleIndex n))
    (H : Link 4 (doubleIndex n) → ℍ) :
    (∑ l : Link 4 n, ‖pairLinear n W H l‖ ^ 2) ≤ (1/4:ℝ) * ∑ e, ‖H e‖ ^ 2 := by
  have hrow (l : Link 4 n) :
      ‖pairLinear n W H l‖ ^ 2 ≤ 2 * ∑ p : Slot, slotWeight p.1 * ‖H (slotLink n l p)‖ ^ 2 := by
    have h := pairLinear_norm n W H l
    rw [sum_path_reads n l (fun e => ‖H e‖)] at h
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    have hw := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset Slot)
      (r := fun p => slotWeight p.1 * ‖H (slotLink n l p)‖)
      (f := fun p => slotWeight p.1)
      (g := fun p => slotWeight p.1 * ‖H (slotLink n l p)‖ ^ 2)
      (fun p _ => slotWeight_nonneg p.1)
      (fun p _ => mul_nonneg (slotWeight_nonneg p.1) (sq_nonneg _))
      (fun _ _ => le_of_eq (by ring))
    rwa [slotWeight_sum] at hw
  refine (sum_le_sum (fun l _ => hrow l)).trans_eq ?_
  simp_rw [← sum_path_reads n _ (fun e => ‖H e‖ ^ 2), ← mul_assoc, ← mul_sum]
  rw [sum_cells_pair n (fun e => ‖H e‖ ^ 2)]
  ring

end Mettapedia.QuantumTheory.YangMills.WilsonIncomingScoreSupport
