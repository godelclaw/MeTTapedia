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

For the half gauge turn at an all-odd corner, the exact outgoing
contact has squared mass `11/512`. A gauge lift constant on each
finer cell supplies the two half-speed incoming contacts.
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


section Columns

def shiftRow {n : ℕ} (l : Link 4 n) : Link 4 n := (l.1 + step l.2, l.2)

private lemma last_slot_eq_shift (n : ℕ) (l : Link 4 n) (δ : Cell 3) :
    slotLink n l (2, δ) = slotLink n (shiftRow l) (0, δ) := by
  refine Prod.ext ?_ rfl
  change _ = (slotLink n (l.1 + step l.2, l.2) (0, δ)).1
  funext i
  have hd := congrFun (doubleSite_step (n := n) l.2) i
  change doubleCoordinate n (step l.2 i) = (step l.2 : Site 4 (doubleIndex n)) i +
    (step l.2 : Site 4 (doubleIndex n)) i at hd
  induction i using l.2.succAboveCases
  · have hs : doubleCoordinate n (1 : ZMod (n + 3)) = 1 + 1 := by
      simpa [step] using hd
    simp [slotLink, offset, Pi.add_apply, map_add, hs, step, add_assoc,
      show (2 : ZMod (doubleIndex n + 3)) = 1 + 1 by ring]
  · simp [slotLink, offset, Pi.add_apply, map_add, step, Fin.succAbove_ne]

private lemma halfLink_slot_castSucc (n : ℕ) (l : Link 4 n) (a : Fin 2) (δ : Cell 3) :
    halfLink (slotLink n l (a.castSucc, δ)) = l := by
  rw [← first_slot]
  exact halfLink_cellPoint _ _ _

private lemma halfLink_slot_zero (n : ℕ) (l : Link 4 n) (δ : Cell 3) :
    halfLink (slotLink n l (0, δ)) = l :=
  halfLink_slot_castSucc n l 0 δ

private lemma halfLink_slot_one (n : ℕ) (l : Link 4 n) (δ : Cell 3) :
    halfLink (slotLink n l (1, δ)) = l :=
  halfLink_slot_castSucc n l 1 δ

private lemma eq_slot_odd (n : ℕ) (l k : Link 4 n) (p : Slot) (δ : Cell 3) :
    slotLink n l p = slotLink n k (1, δ) ↔ l = k ∧ p = (1, δ) := by
  constructor
  · intro h
    have hp := congrArg (fun e : Link 4 (doubleIndex n) => (parity e.1 e.2).val) h
    change (parity (slotLink n l p).1 l.2).val =
      (parity (slotLink n k (1, δ)).1 k.2).val at hp
    rw [slot_parity, slot_parity] at hp
    rcases p with ⟨a, η⟩
    obtain rfl : a = 1 := by
      apply Fin.ext
      have ha := a.isLt
      change a.val % 2 = 1 at hp
      omega
    have hl := congrArg halfLink h
    rw [halfLink_slot_one, halfLink_slot_one] at hl
    subst k
    exact ⟨rfl, slotLink_injective n l h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma eq_slot_zero (n : ℕ) (l k : Link 4 n) (η δ : Cell 3) :
    slotLink n l (0, η) = slotLink n k (0, δ) ↔ l = k ∧ η = δ := by
  constructor
  · intro h
    have hl := congrArg halfLink h
    rw [halfLink_slot_zero, halfLink_slot_zero] at hl
    subst k
    exact ⟨rfl, congrArg Prod.snd (slotLink_injective n l h)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- An odd link belongs to exactly one coarse row with coefficient one eighth. -/
theorem block_single_odd (n : ℕ) (k : Link 4 n) (δ : Cell 3) :
    block (Pi.single (slotLink n k (1, δ)) (1:ℝ)) =
      (1/8:ℝ) • Pi.single k 1 := by
  funext l
  unfold block
  rw [sum_path_reads]
  by_cases h : l = k
  · subst l
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    rw [sum_eq_single (1, δ)]
    · simp [slotWeight]
    · intro p _ hp
      have hn : slotLink n k p ≠ slotLink n k (1, δ) := fun he =>
        hp ((eq_slot_odd n k k p δ).mp he).2
      simp [hn]
    · simp
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, h, ↓reduceIte, mul_zero]
    apply sum_eq_zero
    intro p _
    have hn : slotLink n l p ≠ slotLink n k (1, δ) := fun he =>
      h ((eq_slot_odd n l k p δ).mp he).1
    simp [hn]

/-- An even link belongs to the two consecutive coarse rows with equal weights. -/
theorem block_single_even (n : ℕ) (k : Link 4 n) (δ : Cell 3) :
    block (Pi.single (slotLink n k (0, δ)) (1:ℝ)) =
      fun l => (1/16:ℝ) * ((Pi.single k 1 : Link 4 n → ℝ) l + (Pi.single k 1 : Link 4 n → ℝ) (shiftRow l)) := by
  funext l
  unfold block
  rw [sum_path_reads, Fintype.sum_prod_type, Fin.sum_univ_three]
  have hmid (p : Cell 3) : slotLink n l (1, p) ≠ slotLink n k (0, δ) := fun he => by
    have h := (eq_slot_odd n k l (0, δ) p).mp he.symm
    exact (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst h.2)
  simp only [Pi.single_apply, eq_slot_zero, last_slot_eq_shift, hmid, ↓reduceIte, mul_zero,
    sum_const_zero, add_zero]
  have hrow (row : Link 4 n) (a : Fin 3) (ha : a = 0 ∨ a = 2) :
      (∑ η : Cell 3, slotWeight a *
        (if row = k ∧ η = δ then (1:ℝ) else 0)) = (1/16:ℝ) * (if row = k then 1 else 0) := by
    have hw : slotWeight a = 1/16 := by
      rcases ha with rfl | rfl <;> norm_num [slotWeight, show (2 : Fin 3) ≠ 1 by decide]
    rw [sum_eq_single δ]
    · simp [hw]
    · intro η _ hη
      simp [hη]
    · simp
  rw [hrow l 0 (Or.inl rfl), hrow (shiftRow l) 2 (Or.inr rfl)]
  ring

end Columns

section LeafTrial

open WilsonMaxwellBlock (gradient)

def leafSite (n : ℕ) (x : Site 4 n) : Site 4 (doubleIndex n) :=
  cellPoint x 1

def leafRow (n : ℕ) (x : Site 4 n) : Link 4 n := (x, Fin.last 3)

/-- The last-direction link out of the all-odd corner. -/
def leafLink (n : ℕ) (x : Site 4 n) : Link 4 (doubleIndex n) :=
  slotLink n (leafRow n x) (1, 1)

/-- The one rooted tree edge into the all-odd corner. -/
def leafStem (n : ℕ) (x : Site 4 n) : Link 4 (doubleIndex n) :=
  slotLink n (leafRow n x) (0, 1)

lemma leafLink_eq (n : ℕ) (x : Site 4 n) : leafLink n x = (leafSite n x, Fin.last 3) := by
  change slotLink n (leafRow n x) ((1 : Fin 2).castSucc, 1) = _
  rw [← first_slot n (leafRow n x) 1 1]
  have hb : cellBits (Fin.last 3) ((1 : Fin 2), 1) = (1 : Cell 4) := by
    funext i
    induction i using (Fin.last 3).succAboveCases <;> simp [cellBits]
  change (cellPoint x (cellBits (Fin.last 3) (1, 1)), Fin.last 3) = _
  rw [hb]
  rfl

lemma leafStem_endpoint (n : ℕ) (x : Site 4 n) :
    (leafStem n x).1 + step (Fin.last 3) = leafSite n x := by
  have he := (second_slot n (leafRow n x) 0 1).trans (leafLink_eq n x)
  change (slotLink n (leafRow n x) ((0 : Fin 2).castSucc, 1)).1 + step (Fin.last 3) = _
  rw [← first_slot n (leafRow n x) 0 1]
  exact congrArg Prod.fst he

/-- A half gauge turn of the leaf with the selected link kept at unit
speed and the incoming tree link fixed. -/
def leafTrial (n : ℕ) (x : Site 4 n) : Link 4 (doubleIndex n) → ℝ :=
  (-1/2:ℝ) • gradient (Pi.single (leafSite n x) (1:ℝ)) +
    (1/2:ℝ) • Pi.single (leafLink n x) 1 + (1/2:ℝ) • Pi.single (leafStem n x) 1

set_option maxHeartbeats 850000 in
private lemma siteAverage_leaf (n : ℕ) (x : Site 4 n) :
    siteAverage (Pi.single (leafSite n x) (1:ℝ)) = (1/16:ℝ) • Pi.single x 1 := by
  funext y
  have he (ε : Cell 4) : cellPoint y ε = leafSite n x ↔ y = x ∧ ε = 1 := by
    constructor
    · intro h
      have hh : (y, ε) = (x, 1) := (cellPoint_bijective 4 n).1
        (show cellPoint y ε = cellPoint x 1 from h)
      exact ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  simp only [siteAverage, Pi.smul_apply, smul_eq_mul, Pi.single_apply, he]
  rw [sum_eq_single (1 : Cell 4)]
  · simp
  · intro ε _ hε
    simp [hε]
  · simp

private lemma block_smul {n : ℕ} (a : ℝ) (F : Link 4 (doubleIndex n) → ℝ) :
    block (a • F) = a • block F := by
  funext l
  simp only [block, Pi.smul_apply, smul_eq_mul, ← mul_add, ← mul_sum]
  ring

theorem block_leafTrial (n : ℕ) (x : Site 4 n) (l : Link 4 n) :
    block (leafTrial n x) l =
      if l.2 = Fin.last 3 then (1/8:ℝ) * (Pi.single (leafRow n x) 1 : Link 4 n → ℝ) l
      else (-1/32:ℝ) * gradient (Pi.single x (1:ℝ)) l := by
  rw [leafTrial, MaxwellAveragedAnchors.block_add, MaxwellAveragedAnchors.block_add,
    block_smul, block_smul, block_smul, block_gradient,
    siteAverage_leaf, leafLink, leafStem, block_single_odd, block_single_even]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gradient, Pi.single_apply,
    shiftRow, leafRow]
  rcases l with ⟨y, μ⟩
  simp only [Prod.mk.injEq]
  by_cases h : μ = Fin.last 3
  · subst μ
    simp only [and_true, ↓reduceIte]
    ring
  · simp only [h, and_false, ↓reduceIte]
    ring

private lemma step_ne_zero (n : ℕ) (μ : Fin 4) : (step (n := n) μ : Site 4 n) ≠ 0 := by
  intro h
  have hh := congrArg (ZMod.val : ZMod (n+3) → ℕ) (congrFun h μ)
  simp only [step, ite_true, Pi.zero_apply, ZMod.val_zero, ZMod.val_one_eq_one_mod,
    Nat.mod_eq_of_lt (by omega : 1 < n+3)] at hh
  omega

private lemma leafStem_tree (n : ℕ) (x : Site 4 n) : IsTree (leafStem n x) :=
  (last_slot_tree_iff n x (0, 1)).mpr (by decide)

private lemma leafLink_not_tree (n : ℕ) (x : Site 4 n) : ¬IsTree (leafLink n x) :=
  fun h => (last_slot_tree_iff n x (1, 1)).mp h rfl

private lemma leafStem_ne_leafLink (n : ℕ) (x : Site 4 n) :
    leafStem n x ≠ leafLink n x := fun h =>
  leafLink_not_tree n x (h ▸ leafStem_tree n x)

private lemma leafParity (n : ℕ) (x : Site 4 n) : parity (leafSite n x) = 1 :=
  SU2WilsonAveragedFourier.parity_cellPoint x 1

/-- Only one tree link meets the leaf. -/
theorem eq_leafStem_of_tree_incident (n : ℕ) (x : Site 4 n)
    (e : Link 4 (doubleIndex n)) (ht : IsTree e)
    (h : e.1 = leafSite n x ∨ e.1 + step e.2 = leafSite n x) : e = leafStem n x := by
  rcases h with h | h
  · have hh := ht.1
    rw [h, leafParity] at hh
    exact ((by decide : (1 : Fin 2) ≠ 0) hh).elim
  · rcases e with ⟨y, μ⟩
    change y + step μ = leafSite n x at h
    obtain rfl : μ = Fin.last 3 := by
      by_contra hn
      have hl : μ < Fin.last 3 := by
        have hμ := μ.isLt
        have hv : μ.val ≠ 3 := fun he => hn (Fin.ext he)
        change μ.val < 3
        omega
      have hz := congrFun (congrArg parity h) (Fin.last 3)
      rw [WilsonMaxwellBlock.parity_add_step_of_ne y μ _ (ne_comm.mp hn), leafParity] at hz
      have hh := ht.2 (Fin.last 3) hl
      rw [hh] at hz
      exact (by decide : (0 : Fin 2) ≠ 1) hz
    refine Prod.ext ?_ rfl
    exact add_right_cancel (h.trans (leafStem_endpoint n x).symm)

theorem leafTrial_tree_zero (n : ℕ) (x : Site 4 n) (e : Link 4 (doubleIndex n))
    (ht : IsTree e) : leafTrial n x e = 0 := by
  have hn : e ≠ leafLink n x := fun h => leafLink_not_tree n x (h ▸ ht)
  by_cases he : e = leafStem n x
  · subst e
    have hs : (leafStem n x).1 ≠ leafSite n x := by
      intro hh
      have hg := leafStem_endpoint n x
      rw [hh] at hg
      exact step_ne_zero (doubleIndex n) (Fin.last 3)
        (add_left_cancel (hg.trans (add_zero _).symm))
    have hp : (leafStem n x).1 + step (leafStem n x).2 = leafSite n x :=
      leafStem_endpoint n x
    norm_num [leafTrial, gradient, Pi.single_apply, hs, hp, hn]
  · have h₁ : e.1 ≠ leafSite n x := fun h =>
      he (eq_leafStem_of_tree_incident n x e ht (Or.inl h))
    have h₂ : e.1 + step e.2 ≠ leafSite n x := fun h =>
      he (eq_leafStem_of_tree_incident n x e ht (Or.inr h))
    simp [leafTrial, gradient, h₁, h₂, he, hn]

theorem leafTrial_selected (n : ℕ) (x : Site 4 n) :
    leafTrial n x (leafLink n x) = 1 := by
  have he := leafLink_eq n x
  have hs := step_ne_zero (doubleIndex n) (leafLink n x).2
  have hstem : leafLink n x ≠ leafStem n x := (leafStem_ne_leafLink n x).symm
  have hf : (leafLink n x).1 = leafSite n x := congrArg Prod.fst he
  norm_num [leafTrial, gradient, Pi.single_apply, hf, hs, hstem]

private lemma siteGradient_square_sum (n : ℕ) (x : Site 4 n) (μ : Fin 4) :
    (∑ y : Site 4 n, (gradient (Pi.single x (1:ℝ)) (y, μ)) ^ 2) = 2 := by
  have hpoint (y : Site 4 n) :
      (gradient (Pi.single x (1:ℝ)) (y, μ)) ^ 2 =
        (Pi.single x 1 : Site 4 n → ℝ) (y + step μ) + (Pi.single x 1 : Site 4 n → ℝ) y := by
    simp only [gradient, Pi.single_apply]
    by_cases h₁ : y + step μ = x <;> by_cases h₂ : y = x
    · subst y
      have hz : (step μ : Site 4 n) = 0 := add_left_cancel (h₁.trans (add_zero _).symm)
      exact (step_ne_zero n μ hz).elim
    all_goals norm_num [h₁,h₂,step_ne_zero]
  simp_rw [hpoint, sum_add_distrib]
  have ht := Equiv.sum_comp (Equiv.addRight (step μ : Site 4 n)) (Pi.single x (1:ℝ))
  change (∑ a : Site 4 n, (Pi.single x 1 : Site 4 n → ℝ) (a + step μ)) = _ at ht
  rw [ht]
  norm_num

/-- Exact squared outgoing contact of the leaf trial at alignment. -/
theorem leafTrial_top_square (n : ℕ) (x : Site 4 n) :
    (∑ l : Link 4 n, (block (leafTrial n x) l) ^ 2) = 11/512 := by
  simp only [block_leafTrial, Fintype.sum_prod_type]
  rw [sum_comm]
  have h (μ : Fin 4) :
      (∑ y : Site 4 n, (if μ = Fin.last 3 then
        (1/8:ℝ) * (Pi.single (leafRow n x) 1 : Link 4 n → ℝ) (y, μ)
        else (-1/32:ℝ) * gradient (Pi.single x (1:ℝ)) (y, μ)) ^ 2) =
        if μ = Fin.last 3 then 1/64 else 1/512 := by
    by_cases hμ : μ = Fin.last 3
    · subst μ
      simp only [↓reduceIte, leafRow, Pi.single_apply, Prod.mk.injEq, and_true]
      simp_rw [mul_pow, ite_pow, one_pow, zero_pow (by decide : (2:ℕ) ≠ 0), ← mul_sum]
      norm_num
    · simp only [hμ, ↓reduceIte, mul_pow, ← mul_sum, siteGradient_square_sum]
      norm_num
  rw [show (∑ μ : Fin 4, ∑ y : Site 4 n,
      (if μ = Fin.last 3 then
        (1/8:ℝ) * (Pi.single (leafRow n x) 1 : Link 4 n → ℝ) (y, μ)
        else (-1/32:ℝ) * gradient (Pi.single x (1:ℝ)) (y, μ)) ^ 2) =
      ∑ μ : Fin 4, if μ = Fin.last 3 then 1/64 else 1/512 from sum_congr rfl (fun μ _ => h μ)]
  rw [Fin.sum_univ_four]
  norm_num [Fin.ext_iff]

/-- The two half-speed incoming turns and the outgoing path contact
in the aligned Gaussian comparison. -/
theorem leafTrial_contact_mass (n : ℕ) (x : Site 4 n) :
    (∑ l : Link 4 n, (block (leafTrial n x) l)^2) +
      (∑ e : Link 4 (doubleIndex n), (leafTrial n x e -
        ((-1/2:ℝ) • gradient (Pi.single (leafSite n x) (1:ℝ))) e)^2) = 267/512 := by
  rw [leafTrial_top_square]
  have h (e : Link 4 (doubleIndex n)) :
      (leafTrial n x e - ((-1/2:ℝ) • gradient (Pi.single (leafSite n x) (1:ℝ))) e)^2 =
        (1/4:ℝ) * ((Pi.single (leafLink n x) 1 : Link 4 (doubleIndex n) → ℝ) e +
          (Pi.single (leafStem n x) 1 : Link 4 (doubleIndex n) → ℝ) e) := by
    have hne := leafStem_ne_leafLink n x
    simp only [leafTrial, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hq : e = leafLink n x <;> by_cases ht : e = leafStem n x
    · exact (hne (ht.symm.trans hq)).elim
    all_goals norm_num [hq, ht, hne, hne.symm]
  simp_rw [h, ← mul_sum, sum_add_distrib]
  norm_num

open WilsonMaxwellBlock (lowerSite lowerSite_add_step)

/-- A gradient whose potential is constant on each dyadic cell reproduces
its original gradient under the ordered pair average. -/
theorem block_cell_gradient (n : ℕ) (φ : Site 4 n → ℝ) :
    block (gradient (φ ∘ lowerSite)) = gradient φ := by
  rw [block_gradient]
  have h : siteAverage (φ ∘ lowerSite) = φ := by
    funext x
    simp only [siteAverage, Function.comp_apply, SU2WilsonAveragedFourier.lowerSite_cellPoint,
      sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h]

theorem cell_gradient_tree_zero (n : ℕ) (φ : Site 4 n → ℝ)
    (e : Link 4 (doubleIndex n)) (ht : IsTree e) :
    gradient (φ ∘ lowerSite) e = 0 := by
  have hn : parity e.1 e.2 ≠ 1 := by rw [ht.1]; decide
  simp [gradient, lowerSite_add_step, hn]

/-- Simultaneous leaf turns may have arbitrary real amplitudes. -/
def leafTrialSum (n : ℕ) (a : Site 4 n → ℝ) : Link 4 (doubleIndex n) → ℝ :=
  ∑ x, a x • leafTrial n x

theorem block_leafTrialSum (n : ℕ) (a : Site 4 n → ℝ) (l : Link 4 n) :
    block (leafTrialSum n a) l =
      if l.2 = Fin.last 3 then (1/8:ℝ) * a l.1 else (-1/32:ℝ) * gradient a l := by
  have hsum (S : Finset (Site 4 n)) :
      block (∑ x ∈ S, a x • leafTrial n x) = ∑ x ∈ S, a x • block (leafTrial n x) := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [sum_empty]
      funext e
      simp [block]
    | insert x S hx ih =>
      rw [sum_insert hx, sum_insert hx, MaxwellAveragedAnchors.block_add, block_smul, ih]
  have hp (y : Site 4 n) : (∑ x, a x * (Pi.single x 1 : Site 4 n → ℝ) y) = a y := by
    rw [sum_eq_single y]
    · simp
    · intro x _ h
      simp [Pi.single_eq_of_ne h.symm]
    · simp
  unfold leafTrialSum
  rw [hsum univ, Finset.sum_apply]
  simp_rw [Pi.smul_apply, smul_eq_mul, block_leafTrial]
  by_cases hl : l.2 = Fin.last 3
  · rcases l with ⟨y, μ⟩
    change μ = Fin.last 3 at hl
    subst μ
    simp only [leafRow, ↓reduceIte]
    simp_rw [show ∀ x : Site 4 n,
      (Pi.single (x, Fin.last 3) 1 : Link 4 n → ℝ) (y, Fin.last 3) =
        (Pi.single x 1 : Site 4 n → ℝ) y from fun x => by simp [Pi.single_apply],
      mul_left_comm (a _) (1/8:ℝ), ← mul_sum, hp]
  · simp only [hl, ↓reduceIte, gradient, mul_left_comm (a _) (-1/32:ℝ)]
    simp_rw [← mul_sum, mul_sub, sum_sub_distrib, hp]
    ring

end LeafTrial

section OddRowRotation

open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (quaternion quaternion_mul quaternion_one)
open SU2WilsonAveragedPaths (path mean)
open SU2WilsonAveragedClassical (path_eq_gaugeFix_pair)
open WilsonBlockGauge (gaugeFix coordinateGauge_eq_one)
open SU2WilsonAveragedKernel (rho frame frame_apply rho_frame)

private lemma path_of_treeFixed (n : ℕ) (U : Field (doubleIndex n))
    (hU : ∀ e, IsTree e → U e = 1) (l : Link 4 n) (ε : Cell 4) :
    path U l ε = U (cellPoint l.1 ε, l.2) * U (cellPoint l.1 ε + step l.2, l.2) := by
  have hg : gaugeFix U = U := by
    unfold gaugeFix
    rw [coordinateGauge_eq_one U hU]
    funext e
    simp [WilsonDyadicGeometry.gaugeAct]
  rw [path_eq_gaugeFix_pair, hg]

/-- At the last axial direction the rooted mean is the linear average of
the eight middle variables. The even links in these paths are tree links. -/
theorem mean_last_odd (n : ℕ) (U : Field (doubleIndex n))
    (hU : ∀ e, IsTree e → U e = 1) (x : Site 4 n) :
    mean U (leafRow n x) =
      (1/8:ℝ) • ∑ δ : Cell 3, quaternion (U (slotLink n (leafRow n x) (1, δ))) := by
  have hp (a : Fin 2) (δ : Cell 3) :
      path U (leafRow n x) (cellBits (Fin.last 3) (a, δ)) =
        U (slotLink n (leafRow n x) (1, δ)) := by
    change path U (leafRow n x) (cellBits (leafRow n x).2 (a, δ)) = _
    rw [path_of_treeFixed n U hU, first_slot, second_slot]
    fin_cases a
    · have htree := (last_slot_tree_iff n x (0, δ)).mpr (by decide : (0 : Fin 3) ≠ 1)
      change IsTree (slotLink n (leafRow n x) (0, δ)) at htree
      change U (slotLink n (leafRow n x) (0, δ)) * _ = _
      rw [hU _ htree, one_mul]
      rfl
    · have htree := (last_slot_tree_iff n x (2, δ)).mpr (by decide : (2 : Fin 3) ≠ 1)
      change IsTree (slotLink n (leafRow n x) (2, δ)) at htree
      change _ * U (slotLink n (leafRow n x) (2, δ)) = _
      rw [hU _ htree, mul_one]
      rfl
  unfold mean
  rw [← (cellBits (Fin.last 3)).sum_comp
    (fun ε => quaternion (path U (leafRow n x) ε)), Fintype.sum_prod_type]
  simp_rw [hp]
  rw [Fin.sum_univ_two, ← two_smul ℝ, smul_smul]
  norm_num

/-- Rotate the middle links in each last-direction row together. Every
selected row has its own rotation, and the rooted tree remains fixed. -/
def lastOddRotate (n : ℕ) (a : Site 4 n → SU2) (U : Field (doubleIndex n)) :
    Field (doubleIndex n) := fun e =>
  if e.2 = Fin.last 3 ∧ parity e.1 e.2 = 1 then a (halfLink e).1 * U e else U e

theorem lastOddRotate_tree (n : ℕ) (a : Site 4 n → SU2) (U : Field (doubleIndex n))
    (e : Link 4 (doubleIndex n)) (ht : IsTree e) : lastOddRotate n a U e = U e := by
  simp [lastOddRotate, ht.1]

private lemma lastOddRotate_slot (n : ℕ) (a : Site 4 n → SU2) (U : Field (doubleIndex n))
    (x : Site 4 n) (δ : Cell 3) :
    lastOddRotate n a U (slotLink n (leafRow n x) (1, δ)) =
      a x * U (slotLink n (leafRow n x) (1, δ)) := by
  have hodd : parity (slotLink n (leafRow n x) (1, δ)).1 (Fin.last 3) = 1 :=
    Fin.ext (slot_parity n (leafRow n x) (1, δ))
  have hrow := halfLink_slot_one n (leafRow n x) δ
  unfold lastOddRotate
  rw [ite_eq_left ⟨rfl, hodd⟩, hrow]
  rfl

theorem mean_lastOddRotate (n : ℕ) (a : Site 4 n → SU2) (U : Field (doubleIndex n))
    (hU : ∀ e, IsTree e → U e = 1) (x : Site 4 n) :
    mean (lastOddRotate n a U) (leafRow n x) = quaternion (a x) * mean U (leafRow n x) := by
  have hrot (e) (ht : IsTree e) : lastOddRotate n a U e = 1 := by
    rw [lastOddRotate_tree n a U e ht, hU e ht]
  rw [mean_last_odd n _ hrot, mean_last_odd n U hU]
  simp_rw [lastOddRotate_slot, quaternion_mul]
  rw [← mul_sum, mul_smul_comm]

set_option maxHeartbeats 750000 in
theorem mean_lastOddRotate_of_ne (n : ℕ) (a : Site 4 n → SU2) (U : Field (doubleIndex n))
    (hU : ∀ e, IsTree e → U e = 1) (l : Link 4 n) (hl : l.2 ≠ Fin.last 3) :
    mean (lastOddRotate n a U) l = mean U l := by
  have hrot (e) (ht : IsTree e) : lastOddRotate n a U e = 1 := by
    rw [lastOddRotate_tree n a U e ht, hU e ht]
  have he (e : Link 4 (doubleIndex n)) (h : e.2 ≠ Fin.last 3) :
      lastOddRotate n a U e = U e := by
    unfold lastOddRotate
    rw [ite_eq_right (fun k => h k.1)]
  have hp (ε : Cell 4) : path (lastOddRotate n a U) l ε = path U l ε := by
    rw [path_of_treeFixed n _ hrot, path_of_treeFixed n _ hU,
      he (cellPoint l.1 ε, l.2) hl, he (cellPoint l.1 ε + step l.2, l.2) hl]
  simp only [mean, hp]

/-- Transfer the rotation of the middle links to the retained argument.
The identity holds even when an averaged center is zero. -/
theorem density_lastOddRotate (n : ℕ) (s : ℝ) (a : Site 4 n → SU2)
    (V : Field n) (U : Field (doubleIndex n)) (hU : ∀ e, IsTree e → U e = 1) :
    SU2WilsonAveragedBlock.density n s (V, lastOddRotate n a U) =
      SU2WilsonAveragedBlock.density n s
        ((fun l => if l.2 = Fin.last 3 then (a l.1)⁻¹ * V l else V l), U) := by
  apply prod_congr rfl
  rintro ⟨x, μ⟩ _
  by_cases h : μ = Fin.last 3
  · subst μ
    change rho s (mean (lastOddRotate n a U) (leafRow n x)) (V (leafRow n x)) =
      rho s (mean U (leafRow n x)) (if (Fin.last 3) = Fin.last 3 then
        (a x)⁻¹ * V (leafRow n x) else V (leafRow n x))
    rw [mean_lastOddRotate n a U hU]
    simpa only [frame_apply, quaternion_one, inv_one, mul_one, ↓reduceIte,
      ← mul_assoc, mul_inv_cancel, one_mul] using
      rho_frame s (a x) 1 ((a x)⁻¹ * V (leafRow n x)) (mean U (leafRow n x))
  · change rho s (mean (lastOddRotate n a U) (x, μ)) (V (x, μ)) =
      rho s (mean U (x, μ)) (if μ = Fin.last 3 then (a x)⁻¹ * V (x, μ) else V (x, μ))
    rw [mean_lastOddRotate_of_ne n a U hU (x, μ) h]
    rw [ite_eq_right h]

open scoped InnerProductSpace in
/-- The two incoming linear responses at a shifted odd link combine into
one score coefficient proportional to the older center's error. -/
theorem oddRow_score_cancel (A v m : ℍ) (hA : A.re = 0) :
    (4/9:ℝ) * ((1/8:ℝ) * ⟪A, v⟫_ℝ) + (1/18:ℝ) * ⟪A * v, m⟫_ℝ =
      (1/18:ℝ) * ⟪A * v, m - 1⟫_ℝ := by
  have hi : ⟪A * v, (1:ℍ)⟫_ℝ = -⟪A, v⟫_ℝ := by
    simp [Quaternion.inner_def, Quaternion.re_mul, hA]
    ring
  rw [inner_sub_right, hi]
  ring

end OddRowRotation

end Mettapedia.QuantumTheory.YangMills.WilsonIncomingScoreSupport
