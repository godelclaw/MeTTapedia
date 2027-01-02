/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.Combinatorics.PolymerGas.ConnectedDecomposition
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-!
# Components selected by a seed set

The closure of a seed set in a finite induced graph is determined by
its components and its immediate exterior. For two nested excursion
sets this separates the small boundary condition from the larger
product cutoff on the remaining coordinates.
-/

noncomputable section

set_option autoImplicit false

open Finset
open scoped Classical

namespace Mettapedia.Combinatorics.PolymerGas

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The union of components of `A` containing a vertex in `S`. -/
def seedClosure (A S : Finset V) : Finset V :=
  ((componentFamily G A).filter (fun C => (C ∩ S).Nonempty)).biUnion id

/-- The set and all its graph neighbors. -/
def componentHalo (C : Finset V) : Finset V :=
  C ∪ C.biUnion (fun u => G.neighborFinset u)

private theorem component_subset {A K : Finset V} (hK : K ∈ componentFamily G A) :
    K ⊆ A := by
  intro v hv
  rw [← biUnion_componentFamily G A]
  exact mem_biUnion.mpr ⟨K, hK, hv⟩

private theorem mem_componentHalo_of_adj {C : Finset V} {u v : V}
    (hu : u ∈ C) (h : G.Adj u v) : v ∈ componentHalo G C :=
  mem_union_right _ (mem_biUnion.mpr ⟨u, hu, (G.mem_neighborFinset u v).mpr h⟩)

/-- A candidate seeded closure must contain the seeds, meet the seed set
in each of its components, and have no allowed neighbor outside it. -/
theorem seedClosure_eq_iff {A S C : Finset V} (hSA : S ⊆ A) :
    seedClosure G A S = C ↔
      C ⊆ A ∧ S ⊆ C ∧ Disjoint (componentHalo G C \ C) A ∧
        ∀ K ∈ componentFamily G C, (K ∩ S).Nonempty := by
  let components := componentFamily G A
  let selected := components.filter (fun K => (K ∩ S).Nonempty)
  have hcomponents : IsComponentFamily G components := isComponentFamily_componentFamily G A
  have hsub : selected ⊆ components := filter_subset _ _
  constructor
  · rintro rfl
    have hfamily : IsComponentFamily G selected :=
      ⟨fun K hK => hcomponents.1 K (hsub hK),
        fun K hK L hL hKL => hcomponents.2.1 (hsub hK) (hsub hL) hKL,
        fun K hK L hL => hcomponents.2.2 K (hsub hK) L (hsub hL)⟩
    change selected.biUnion id ⊆ A ∧ S ⊆ selected.biUnion id ∧
      Disjoint (componentHalo G (selected.biUnion id) \ selected.biUnion id) A ∧
        ∀ K ∈ componentFamily G (selected.biUnion id), (K ∩ S).Nonempty
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨K, hK, hvK⟩ := mem_biUnion.mp hv
      exact component_subset G (hsub hK) hvK
    · intro s hs
      have hsA : s ∈ components.biUnion id := by
        simpa only [components, biUnion_componentFamily] using hSA hs
      obtain ⟨K, hK, hsK⟩ := mem_biUnion.mp hsA
      exact mem_biUnion.mpr ⟨K, mem_filter.mpr ⟨hK, s, mem_inter.mpr ⟨hsK, hs⟩⟩, hsK⟩
    · refine disjoint_left.mpr fun v hv hvA => ?_
      obtain ⟨hvHalo, hvNot⟩ := mem_sdiff.mp hv
      have hvNeighbors := (mem_union.mp hvHalo).resolve_left hvNot
      obtain ⟨u, hu, huv⟩ := mem_biUnion.mp hvNeighbors
      obtain ⟨K, hK, huK⟩ := mem_biUnion.mp hu
      have hvAll : v ∈ components.biUnion id := by
        simpa only [components, biUnion_componentFamily] using hvA
      exact hvNot (mem_biUnion.mpr
        ⟨K, hK, hcomponents.mem_of_adj (hsub hK) huK hvAll ((G.mem_neighborFinset u v).mp huv)⟩)
    · have heq : componentFamily G (selected.biUnion id) = selected :=
        (isComponentFamily_componentFamily G _).eq_of_biUnion_eq hfamily
          (biUnion_componentFamily G _)
      intro K hK
      rw [heq] at hK
      exact (mem_filter.mp hK).2
  · rintro ⟨hCA, hSC, hboundary, hseeds⟩
    change selected.biUnion id = C
    apply Subset.antisymm
    · intro v hv
      obtain ⟨K, hK, hvK⟩ := mem_biUnion.mp hv
      obtain ⟨s, hs⟩ := (mem_filter.mp hK).2
      obtain ⟨hsK, hsS⟩ := mem_inter.mp hs
      have hwalk {a b : (K : Set V)} (p : (G.induce (K : Set V)).Walk a b)
          (ha : a.1 ∈ C) : b.1 ∈ C := by
        induction p with
        | nil => exact ha
        | @cons a b c hab p ih =>
          apply ih
          by_contra hb
          exact disjoint_left.mp hboundary
            (mem_sdiff.mpr ⟨mem_componentHalo_of_adj G ha hab, hb⟩)
            (component_subset G (hsub hK) b.2)
      obtain ⟨p⟩ := (hcomponents.1 K (hsub hK)).preconnected ⟨s, hsK⟩ ⟨v, hvK⟩
      exact hwalk p (hSC hsS)
    · intro v hv
      have hvParts : v ∈ (componentFamily G C).biUnion id := by
        simpa only [biUnion_componentFamily] using hv
      obtain ⟨K, hK, hvK⟩ := mem_biUnion.mp hvParts
      obtain ⟨s, hs⟩ := hseeds K hK
      obtain ⟨hsK, hsS⟩ := mem_inter.mp hs
      have hKA : K ⊆ components.biUnion id := by
        rw [show components.biUnion id = A from biUnion_componentFamily G A]
        exact (component_subset G hK).trans hCA
      obtain ⟨L, hL, hKL⟩ := hcomponents.connected_subset_part
        ((isComponentFamily_componentFamily G C).1 K hK) hKA
      exact mem_biUnion.mpr ⟨L,
        mem_filter.mpr ⟨hL, s, mem_inter.mpr ⟨hKL hsK, hsS⟩⟩, hKL hvK⟩

/-- With two thresholds, the smaller bound is required only in the
halo, while the entire remaining interior has the larger bound.
This gives the exact event for each selected component set. -/
theorem seedClosure_thresholds_eq_iff {lo hi : ℝ} (hlohi : lo ≤ hi)
    (angle : V → ℝ) (C : Finset V) :
    seedClosure G (univ.filter (fun v => lo < angle v))
        (univ.filter (fun v => hi < angle v)) = C ↔
      (∀ v ∈ C, lo < angle v) ∧
      (∀ K ∈ componentFamily G C, ∃ v ∈ K, hi < angle v) ∧
      (∀ v ∈ componentHalo G C \ C, angle v ≤ lo) ∧
      (∀ v ∉ componentHalo G C, angle v ≤ hi) := by
  have hSA : (univ.filter (fun v => hi < angle v)) ⊆
      univ.filter (fun v => lo < angle v) := by
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _, hlohi.trans_lt (mem_filter.mp hv).2⟩
  rw [seedClosure_eq_iff G hSA]
  constructor
  · rintro ⟨hCA, hSC, hguard, hK⟩
    refine ⟨fun v hv => (mem_filter.mp (hCA hv)).2, ?_, ?_, ?_⟩
    · intro K h
      obtain ⟨v, hv⟩ := hK K h
      exact ⟨v, (mem_inter.mp hv).1, (mem_filter.mp (mem_inter.mp hv).2).2⟩
    · intro v hv
      exact le_of_not_gt (fun ha => disjoint_left.mp hguard hv (mem_filter.mpr ⟨mem_univ _, ha⟩))
    · intro v hv
      exact le_of_not_gt (fun ha => hv (mem_union_left _ (hSC (mem_filter.mpr ⟨mem_univ _, ha⟩))))
  · rintro ⟨hC, hK, hguard, houter⟩
    refine ⟨fun v hv => mem_filter.mpr ⟨mem_univ _, hC v hv⟩, ?_, ?_, ?_⟩
    · intro v hv
      by_contra hvC
      have ha := (mem_filter.mp hv).2
      by_cases hHalo : v ∈ componentHalo G C
      · exact (not_lt_of_ge ((hguard v (mem_sdiff.mpr ⟨hHalo, hvC⟩)).trans hlohi)) ha
      · exact (not_lt_of_ge (houter v hHalo)) ha
    · exact disjoint_left.mpr fun v hv ha => (not_lt_of_ge (hguard v hv)) (mem_filter.mp ha).2
    · intro K h
      obtain ⟨v, hv, ha⟩ := hK K h
      exact ⟨v, mem_inter.mpr ⟨hv, mem_filter.mpr ⟨mem_univ _, ha⟩⟩⟩

/-! ## A partition with weighted excursion labels -/

/-- The labels 0, 1 and 2 represent no excursion, a moderate excursion,
and a severe excursion. The severe weight is conditional on a moderate label. -/
def excursionLabelWeight (a s : ℝ) (label : Fin 3) : ℝ :=
  if label = 0 then 1 - a else if label = 1 then a * (1 - s) else a * s

@[simp] private theorem labelWeight_zero (a s : ℝ) :
    excursionLabelWeight a s 0 = 1 - a := by simp [excursionLabelWeight]

@[simp] private theorem labelWeight_one (a s : ℝ) :
    excursionLabelWeight a s 1 = a * (1 - s) := by
  simp [excursionLabelWeight, show (1 : Fin 3) ≠ 0 by decide]

@[simp] private theorem labelWeight_two (a s : ℝ) :
    excursionLabelWeight a s 2 = a * s := by
  simp [excursionLabelWeight, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

theorem sum_excursionLabelWeight (a s : ℝ) :
    ∑ label : Fin 3, excursionLabelWeight a s label = 1 := by
  rw [Fin.sum_univ_three]
  simp only [labelWeight_zero, labelWeight_one, labelWeight_two]
  ring

theorem excursionLabelWeight_nonneg {a s : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (label : Fin 3) :
    0 ≤ excursionLabelWeight a s label := by
  unfold excursionLabelWeight
  split_ifs <;> positivity

def excursionClosure (labels : V → Fin 3) : Finset V :=
  seedClosure G (univ.filter (fun i => labels i ≠ 0)) (univ.filter (fun i => labels i = 2))

/-- A label fiber puts the larger cap only on the free complement of the
halo. Each selected component has a severe label. -/
theorem excursionClosure_eq_iff (labels : V → Fin 3) (C : Finset V) :
    excursionClosure G labels = C ↔
      (∀ v ∈ C, labels v ≠ 0) ∧
      (∀ K ∈ componentFamily G C, ∃ v ∈ K, labels v = 2) ∧
      (∀ v ∈ componentHalo G C \ C, labels v = 0) ∧
      (∀ v ∉ componentHalo G C, labels v ≠ 2) := by
  have hmod (i : V) : (0 : ℝ) < (labels i).val ↔ labels i ≠ 0 := by
    generalize labels i = l
    fin_cases l <;> norm_num [Fin.ext_iff]
  have hsev (i : V) : (1 : ℝ) < (labels i).val ↔ labels i = 2 := by
    generalize labels i = l
    fin_cases l <;> norm_num [Fin.ext_iff]
  simpa only [excursionClosure, hmod, hsev, ← not_lt, not_not] using
    (seedClosure_thresholds_eq_iff G (zero_le_one : (0 : ℝ) ≤ 1)
      (fun i => (labels i).val) C)

/-- The exact weight of a sector under independent three-way labels.
Weights can be evaluated pointwise on a group field before integration. -/
def excursionSectorWeight (a s : V → ℝ) (C : Finset V) : ℝ :=
  ∑ labels ∈ univ.filter (fun labels : V → Fin 3 => excursionClosure G labels = C),
    ∏ i, excursionLabelWeight (a i) (s i) (labels i)

theorem sum_excursionSectorWeight (a s : V → ℝ) :
    ∑ C : Finset V, excursionSectorWeight G a s C = 1 := by
  unfold excursionSectorWeight
  rw [sum_fiberwise_of_maps_to (g := excursionClosure G) (fun _ _ => mem_univ _)]
  rw [← Fintype.prod_sum]
  simp only [sum_excursionLabelWeight, prod_const_one]

theorem excursionSectorWeight_nonneg {a s : V → ℝ}
    (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1)
    (hs : ∀ i, 0 ≤ s i) (hs' : ∀ i, s i ≤ 1) (C : Finset V) :
    0 ≤ excursionSectorWeight G a s C :=
  sum_nonneg fun labels _ => prod_nonneg fun i _ =>
    excursionLabelWeight_nonneg (ha i) (ha' i) (hs i) (hs' i) (labels i)

private theorem sum_labelBox {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → Fin 3 → ℝ) (p : I → Fin 3 → Prop) [∀ i, DecidablePred (p i)] :
    (∑ m : I → Fin 3, if ∀ i, p i (m i) then ∏ i, w i (m i) else 0) =
      ∏ i, ∑ l : Fin 3, if p i l then w i l else 0 := by
  classical
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro m _
  by_cases hm : ∀ i, p i (m i)
  · rw [ite_eq_left hm]
    exact prod_congr rfl fun i _ => (ite_eq_left (hm i)).symm
  · rw [ite_eq_right hm]
    obtain ⟨i, hi⟩ := not_forall.mp hm
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

private theorem sum_labelBlocks {J : Type*} [Fintype J] [DecidableEq J]
    (B : J → Finset V) (hcover : ∀ v, ∃ j, v ∈ B j)
    (hdisj : ∀ {j k}, j ≠ k → Disjoint (B j) (B k))
    (w : V → Fin 3 → ℝ) (p : ∀ j, (B j → Fin 3) → Prop) :
    (∑ m : V → Fin 3, if ∀ j, p j (fun i => m i) then ∏ i, w i (m i) else 0) =
      ∏ j, ∑ m : B j → Fin 3, if p j m then ∏ i : B j, w i (m i) else 0 := by
  classical
  let site (x : Σ j : J, B j) : V := x.2.1
  have hbij : Function.Bijective site := by
    constructor
    · rintro ⟨j, v⟩ ⟨k, u⟩ he
      change v.val = u.val at he
      have hjk : j = k := by
        by_contra h
        exact disjoint_left.mp (hdisj h) v.prop (he.symm ▸ u.prop)
      subst k
      congr 1
      exact Subtype.ext he
    · intro i
      obtain ⟨j, hj⟩ := hcover i
      exact ⟨⟨j, ⟨i, hj⟩⟩, rfl⟩
  let e : (Σ j : J, B j) ≃ V := Equiv.ofBijective site hbij
  let g : (V → Fin 3) ≃ (∀ j, B j → Fin 3) :=
    (Equiv.arrowCongr e.symm (Equiv.refl _)).trans (Equiv.piCurry (fun _ _ => Fin 3))
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv g
  intro m
  have hg (j : J) : g m j = fun i : B j => m i := by
    funext i
    simp [g, e, site, Sigma.curry]
  simp only [hg]
  by_cases hm : ∀ j, p j (fun i => m i)
  · rw [ite_eq_left hm]
    calc
      _ = ∏ x : (Σ j : J, B j), w x.2.1 (m x.2.1) :=
        (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm
      _ = _ := by
        rw [Fintype.prod_sigma]
        exact prod_congr rfl fun j _ => (ite_eq_left (hm j)).symm
  · rw [ite_eq_right hm]
    obtain ⟨j, hj⟩ := not_forall.mp hm
    exact (prod_eq_zero (mem_univ j) (ite_eq_right hj)).symm

private theorem sum_labelComponent {I : Type*} [Fintype I] [DecidableEq I]
    (a s : I → ℝ) :
    (∑ m : I → Fin 3, if (∀ i, m i ≠ 0) ∧ (∃ i, m i = 2)
      then ∏ i, excursionLabelWeight (a i) (s i) (m i) else 0) =
      (∏ i, a i) * (1 - ∏ i, (1 - s i)) := by
  classical
  let w (m : I → Fin 3) := ∏ i, excursionLabelWeight (a i) (s i) (m i)
  have hsub (m : I → Fin 3) :
      (if (∀ i, m i ≠ 0) ∧ (∃ i, m i = 2) then w m else 0) =
        (if ∀ i, m i ≠ 0 then w m else 0) - (if ∀ i, m i = 1 then w m else 0) := by
    have he : (∀ i, m i = 1) ↔ (∀ i, m i ≠ 0) ∧ ¬ (∃ i, m i = 2) := by
      constructor
      · intro h
        exact ⟨fun i => h i ▸ (by decide), fun ⟨i, hi⟩ => by
          rw [h i] at hi
          exact (by decide : (1 : Fin 3) ≠ 2) hi⟩
      · rintro ⟨hn, hs⟩ i
        have hni := hn i
        have hsi : m i ≠ 2 := fun hi => hs ⟨i, hi⟩
        generalize m i = l at hni hsi ⊢
        fin_cases l <;> simp_all +decide
    by_cases hm : ∀ i, m i ≠ 0 <;> by_cases hmv : ∃ i, m i = 2 <;> simp [he, hm, hmv]
  have hne (i : I) : (∑ l : Fin 3, if l ≠ 0 then excursionLabelWeight (a i) (s i) l else 0) = a i := by
    rw [Fin.sum_univ_three]
    simp [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]
    ring
  have heq (i : I) : (∑ l : Fin 3, if l = 1 then excursionLabelWeight (a i) (s i) l else 0) =
      a i * (1 - s i) := by
    rw [Fin.sum_univ_three]
    simp [show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide]
  calc
    _ = (∑ m : I → Fin 3, if ∀ i, m i ≠ 0 then w m else 0) -
        ∑ m : I → Fin 3, if ∀ i, m i = 1 then w m else 0 := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun m _ => hsub m
    _ = _ := by
      dsimp only [w]
      rw [sum_labelBox _ (fun _ l => l ≠ 0), sum_labelBox _ (fun _ l => l = 1)]
      simp_rw [hne, heq, prod_mul_distrib]
      ring

private theorem sum_noModerateLabels {I : Type*} [Fintype I] [DecidableEq I]
    (a s : I → ℝ) :
    (∑ m : I → Fin 3, if ∀ i, m i = 0 then ∏ i, excursionLabelWeight (a i) (s i) (m i) else 0) =
      ∏ i, (1 - a i) := by
  rw [sum_labelBox _ (fun _ l => l = 0)]
  apply prod_congr rfl
  intro i _
  rw [Fin.sum_univ_three]
  simp [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]

private theorem sum_noSevereLabels {I : Type*} [Fintype I] [DecidableEq I]
    (a s : I → ℝ) :
    (∑ m : I → Fin 3, if ∀ i, m i ≠ 2 then ∏ i, excursionLabelWeight (a i) (s i) (m i) else 0) =
      ∏ i, (1 - a i * s i) := by
  rw [sum_labelBox _ (fun _ l => l ≠ 2)]
  apply prod_congr rfl
  intro i _
  rw [Fin.sum_univ_three]
  simp [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
  ring

set_option maxHeartbeats 850000 in
/-- The exact three-way sector factors over selected components, the
moderate halo, and the free complement, in the original coordinates. -/
theorem excursionSectorWeight_factor (a s : V → ℝ) (C : Finset V) :
    excursionSectorWeight G a s C =
      (∏ K ∈ componentFamily G C,
        (∏ i ∈ K, a i) * (1 - ∏ i ∈ K, (1 - s i))) *
      (∏ i ∈ componentHalo G C \ C, (1 - a i)) *
      (∏ i ∈ (componentHalo G C)ᶜ, (1 - a i * s i)) := by
  classical
  let H := componentHalo G C
  let parts := componentFamily G C
  let J := parts ⊕ Bool
  let B : J → Finset V
    | .inl K => K.val
    | .inr false => H \ C
    | .inr true => Hᶜ
  let ready : ∀ j : J, (B j → Fin 3) → Prop
    | .inl _, m => (∀ i, m i ≠ 0) ∧ (∃ i, m i = 2)
    | .inr false, m => ∀ i, m i = 0
    | .inr true, m => ∀ i, m i ≠ 2
  have hCH : C ⊆ H := subset_union_left
  have hKC (K : parts) : K.val ⊆ C := component_subset G K.prop
  have hcover (i : V) : ∃ j, i ∈ B j := by
    by_cases hi : i ∈ C
    · rw [← biUnion_componentFamily G C] at hi
      obtain ⟨K, hK, hiK⟩ := mem_biUnion.mp hi
      exact ⟨.inl ⟨K, hK⟩, hiK⟩
    · by_cases hH : i ∈ H
      · exact ⟨.inr false, mem_sdiff.mpr ⟨hH, hi⟩⟩
      · exact ⟨.inr true, mem_compl.mpr hH⟩
  have hdisj {j k : J} (h : j ≠ k) : Disjoint (B j) (B k) := by
    have hside (K : parts) (v : Bool) : Disjoint (B (.inl K)) (B (.inr v)) := by
      refine disjoint_left.mpr fun i hi hg => ?_
      have hiC := hKC K hi
      cases v
      · exact (mem_sdiff.mp hg).2 hiC
      · exact (mem_compl.mp hg) (hCH hiC)
    cases j with
    | inl K =>
      cases k with
      | inl L =>
        exact (isComponentFamily_componentFamily G C).2.1 K.prop L.prop
          (fun he => h (congrArg Sum.inl (Subtype.ext he)))
      | inr v => exact hside K v
    | inr u =>
      cases k with
      | inl L => exact (hside L u).symm
      | inr v =>
        have huv : u ≠ v := fun he => h (congrArg Sum.inr he)
        have hh : Disjoint (H \ C) Hᶜ :=
          disjoint_left.mpr fun i hi hi' => (mem_compl.mp hi') (mem_sdiff.mp hi).1
        cases u <;> cases v <;> first | exact (huv rfl).elim | exact hh | exact hh.symm
  have hready (m : V → Fin 3) :
      excursionClosure G m = C ↔ ∀ j, ready j (fun i => m i) := by
    rw [excursionClosure_eq_iff]
    constructor
    · rintro ⟨hC, hp, hH, hD⟩ (K | v)
      · refine ⟨fun i => hC i (hKC K i.prop), ?_⟩
        obtain ⟨i, hi, hs⟩ := hp K K.prop
        exact ⟨⟨i, hi⟩, hs⟩
      · cases v
        · exact fun i => hH i i.prop
        · exact fun i => hD i (mem_compl.mp i.prop)
    · intro h
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi
        rw [← biUnion_componentFamily G C] at hi
        obtain ⟨K, hK, hiK⟩ := mem_biUnion.mp hi
        exact (h (.inl ⟨K, hK⟩)).1 ⟨i, hiK⟩
      · intro K hK
        obtain ⟨i, hi⟩ := (h (.inl ⟨K, hK⟩)).2
        exact ⟨i, i.prop, hi⟩
      · exact fun i hi => h (.inr false) ⟨i, hi⟩
      · exact fun i hi => h (.inr true) ⟨i, mem_compl.mpr hi⟩
  unfold excursionSectorWeight
  rw [sum_filter]
  simp_rw [hready]
  rw [sum_labelBlocks B hcover hdisj _ ready, Fintype.prod_sum_type]
  let mass (j : J) (m : B j → Fin 3) : ℝ :=
    @ite ℝ (ready j m) (Classical.propDecidable (ready j m))
      (∏ i : B j, excursionLabelWeight (a i) (s i) (m i)) 0
  change (∏ K : parts, ∑ m, mass (.inl K) m) *
    (∏ b : Bool, ∑ m, mass (.inr b) m) = _
  have hCore (K : parts) :
      (∑ m, mass (.inl K) m) =
        (∏ i ∈ K.val, a i) * (1 - ∏ i ∈ K.val, (1 - s i)) := by
    have he := sum_labelComponent (fun i : K.val => a i) (fun i : K.val => s i)
    rw [Finset.prod_coe_sort K.val a, Finset.prod_coe_sort K.val (fun i => 1 - s i)] at he
    refine Eq.trans ?_ he
    apply sum_congr rfl
    intro m _
    simp only [mass, ready, B]
  have hCoreProd :
      (∏ K : parts, ∑ m, mass (.inl K) m) =
        ∏ K ∈ parts, (∏ i ∈ K, a i) * (1 - ∏ i ∈ K, (1 - s i)) := by
    rw [← Finset.prod_coe_sort parts (fun K => (∏ i ∈ K, a i) * (1 - ∏ i ∈ K, (1 - s i)))]
    exact prod_congr rfl fun K _ => hCore K
  rw [hCoreProd]
  rw [show (univ : Finset Bool) = {false, true} by decide, prod_insert (by decide), prod_singleton]
  have hf : (∑ m, mass (.inr false) m) = ∏ i ∈ H \ C, (1 - a i) := by
    rw [← Finset.prod_coe_sort (H \ C) (fun i => 1 - a i)]
    refine Eq.trans ?_ (sum_noModerateLabels (I := ↥(H \ C : Finset V))
      (fun i => a i) (fun i => s i))
    apply sum_congr rfl
    intro m _
    simp only [mass, ready, B]
  have ht : (∑ m, mass (.inr true) m) = ∏ i ∈ Hᶜ, (1 - a i * s i) := by
    rw [← Finset.prod_coe_sort Hᶜ (fun i => 1 - a i * s i)]
    refine Eq.trans ?_ (sum_noSevereLabels (I := ↥(Hᶜ : Finset V))
      (fun i => a i) (fun i => s i))
    apply sum_congr rfl
    intro m _
    simp only [mass, ready, B]
  rw [hf, ht]
  exact (mul_assoc _ _ _).symm

/-- Prescribing severe labels retains the exact sector factorization. A
component already containing a prescribed vertex needs no further severe
vertex. The exterior halo and free products use only unprescribed vertices. -/
theorem excursionSectorWeight_forced_factor (a s : V → ℝ) (F C : Finset V) :
    excursionSectorWeight G (fun i => if i ∈ F then 1 else a i)
      (fun i => if i ∈ F then 1 else s i) C =
      if F ⊆ C then
        (∏ K ∈ componentFamily G C,
          (∏ i ∈ K \ F, a i) * (if Disjoint K F then 1 - ∏ i ∈ K, (1 - s i) else 1)) *
        (∏ i ∈ componentHalo G C \ C, (1 - a i)) *
        (∏ i ∈ (componentHalo G C)ᶜ, (1 - a i * s i))
      else 0 := by
  classical
  rw [excursionSectorWeight_factor]
  by_cases hFC : F ⊆ C
  · rw [ite_eq_left hFC]
    have hHalo (i : V) (hi : i ∈ componentHalo G C \ C) : i ∉ F :=
      fun hiF => (mem_sdiff.mp hi).2 (hFC hiF)
    have hFree (i : V) (hi : i ∈ (componentHalo G C)ᶜ) : i ∉ F :=
      fun hiF => (mem_compl.mp hi) (subset_union_left (hFC hiF))
    have hHaloProd : (∏ i ∈ componentHalo G C \ C, (1 - if i ∈ F then 1 else a i)) =
        ∏ i ∈ componentHalo G C \ C, (1 - a i) :=
      prod_congr rfl (fun i hi => by rw [ite_eq_right (hHalo i hi)])
    have hFreeProd : (∏ i ∈ (componentHalo G C)ᶜ,
          (1 - (if i ∈ F then 1 else a i) * (if i ∈ F then 1 else s i))) =
        ∏ i ∈ (componentHalo G C)ᶜ, (1 - a i * s i) :=
      prod_congr rfl (fun i hi => by rw [ite_eq_right (hFree i hi), ite_eq_right (hFree i hi)])
    rw [hHaloProd, hFreeProd]
    refine congrArg (fun x : ℝ => x * (∏ i ∈ componentHalo G C \ C, (1 - a i)) *
      (∏ i ∈ (componentHalo G C)ᶜ, (1 - a i * s i))) (prod_congr rfl (fun K _ => ?_))
    have hProd : (∏ i ∈ K, if i ∈ F then 1 else a i) = ∏ i ∈ K \ F, a i := by
      rw [← filter_notMem_eq_sdiff, prod_filter]
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ F <;> simp [hi]
    rw [hProd]
    congr 1
    by_cases hKF : Disjoint K F
    · rw [ite_eq_left hKF]
      congr 1
      exact prod_congr rfl fun i hi => by
        rw [ite_eq_right (fun hiF => disjoint_left.mp hKF hi hiF)]
    · obtain ⟨i, hi⟩ := not_disjoint_iff_nonempty_inter.mp hKF
      have hzero : (∏ t ∈ K, (1 - if t ∈ F then 1 else s t)) = 0 := by
        apply prod_eq_zero (mem_inter.mp hi).1
        rw [ite_eq_left (mem_inter.mp hi).2, sub_self]
      rw [ite_eq_right hKF, hzero, sub_zero]
  · rw [ite_eq_right hFC]
    obtain ⟨i, hiF, hiC⟩ := not_subset.mp hFC
    by_cases hiH : i ∈ componentHalo G C
    · have hzero : (∏ t ∈ componentHalo G C \ C, (1 - if t ∈ F then 1 else a t)) = 0 :=
        prod_eq_zero (mem_sdiff.mpr ⟨hiH, hiC⟩) (by rw [ite_eq_left hiF, sub_self])
      rw [hzero, mul_zero, zero_mul]
    · have hzero : (∏ t ∈ (componentHalo G C)ᶜ,
          (1 - (if t ∈ F then 1 else a t) * (if t ∈ F then 1 else s t))) = 0 :=
        prod_eq_zero (mem_compl.mpr hiH) (by rw [ite_eq_left hiF, ite_eq_left hiF, one_mul, sub_self])
      rw [hzero, mul_zero]

/-- A forced sector pays a moderate weight on each unforced core site.
Its lower halo cap and higher free cap remain in the pointwise bound. -/
theorem excursionSectorWeight_forced_le (a s : V → ℝ) (F C : Finset V)
    (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1) (hs : ∀ i, 0 ≤ s i)
    (hs' : ∀ i, s i ≤ 1) :
    excursionSectorWeight G (fun i => if i ∈ F then 1 else a i)
      (fun i => if i ∈ F then 1 else s i) C ≤
      (∏ i ∈ C \ F, a i) * (∏ i ∈ componentHalo G C \ C, (1 - a i)) *
        (∏ i ∈ (componentHalo G C)ᶜ, (1 - a i * s i)) := by
  classical
  have hhalo : 0 ≤ ∏ i ∈ componentHalo G C \ C, (1 - a i) :=
    prod_nonneg fun i _ => sub_nonneg.mpr (ha' i)
  have hfree : 0 ≤ ∏ i ∈ (componentHalo G C)ᶜ, (1 - a i * s i) := by
    refine prod_nonneg fun i _ => sub_nonneg.mpr ?_
    calc
      a i * s i ≤ a i * 1 := mul_le_mul_of_nonneg_left (hs' i) (ha i)
      _ ≤ 1 := by simpa using ha' i
  rw [excursionSectorWeight_forced_factor]
  by_cases hFC : F ⊆ C
  · rw [ite_eq_left hFC]
    apply mul_le_mul_of_nonneg_right _ hfree
    apply mul_le_mul_of_nonneg_right _ hhalo
    calc
      _ ≤ ∏ K ∈ componentFamily G C, ∏ i ∈ K \ F, a i := by
        apply prod_le_prod₀
        · intro K _
          refine mul_nonneg (prod_nonneg fun i _ => ha i) ?_
          split_ifs
          · exact sub_nonneg.mpr (prod_le_one₀ (fun i _ => sub_nonneg.mpr (hs' i))
              (fun i _ => sub_le_self _ (hs i)))
          · exact zero_le_one
        · intro K _
          apply mul_le_of_le_one_right (prod_nonneg fun i _ => ha i)
          split_ifs
          · exact sub_le_self _ (prod_nonneg fun i _ => sub_nonneg.mpr (hs' i))
          · exact le_rfl
      _ = ∏ K ∈ componentFamily G C, ∏ i ∈ K, if i ∈ F then 1 else a i := by
        apply prod_congr rfl
        intro K _
        rw [← filter_notMem_eq_sdiff, prod_filter]
        apply prod_congr rfl
        intro i _
        by_cases hi : i ∈ F <;> simp [hi]
      _ = ∏ i ∈ (componentFamily G C).biUnion id, if i ∈ F then 1 else a i := by
        symm
        exact prod_biUnion (isComponentFamily_componentFamily G C).2.1
      _ = ∏ i ∈ C \ F, a i := by
        rw [biUnion_componentFamily, ← filter_notMem_eq_sdiff, prod_filter]
        apply prod_congr rfl
        intro i _
        by_cases hi : i ∈ F <;> simp [hi]
  · rw [ite_eq_right hFC]
    exact mul_nonneg (mul_nonneg (prod_nonneg fun i _ => ha i) hhalo) hfree

section FamilyInsertion

variable {ι : Type*} [DecidableEq ι]

/-- Sum of the exact masses of the subfamilies of a catalogue. A mass
can contain interactions between all members and can vanish for an
inadmissible family. -/
def familyWeightSum (mass : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ F ∈ S.powerset, mass F

/-- A bound on adding one label to each fixed family bounds the
partition when that label becomes optional. -/
theorem familyWeightSum_insert_le (mass : Finset ι → ℝ)
    {S : Finset ι} {p : ι} (hp : p ∉ S) (a : ℝ)
    (hcost : ∀ F ⊆ S, mass (insert p F) ≤ a * mass F) :
    familyWeightSum mass (insert p S) ≤ (1 + a) * familyWeightSum mass S := by
  unfold familyWeightSum
  rw [Finset.sum_powerset_insert hp, add_mul, one_mul, Finset.mul_sum]
  exact add_le_add le_rfl (Finset.sum_le_sum fun F hF ↦ hcost F (Finset.mem_powerset.mp hF))

/-- Restoring a disjoint catalogue of optional labels costs the product
of their insertion bounds. The exact mass of every other subfamily is
kept in the base partition. -/
theorem familyWeightSum_union_le (mass : Finset ι → ℝ)
    (B S : Finset ι) (hdisj : Disjoint B S) (a : ι → ℝ)
    (ha : ∀ p ∈ S, 0 ≤ a p)
    (hcost : ∀ p ∈ S, ∀ F, p ∉ F → mass (insert p F) ≤ a p * mass F) :
    familyWeightSum mass (B ∪ S) ≤
      (∏ p ∈ S, (1 + a p)) * familyWeightSum mass B := by
  induction S using Finset.induction_on with
  | empty => simp [familyWeightSum]
  | insert p S hp ih =>
    have hpB : p ∉ B := fun h ↦ Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self p S)
    have hpBS : p ∉ B ∪ S := by simp [hpB, hp]
    have hsub : S ⊆ insert p S := Finset.subset_insert p S
    have hS := ih (hdisj.mono_right hsub)
      (fun q hq ↦ ha q (hsub hq)) (fun q hq ↦ hcost q (hsub hq))
    have hstep := familyWeightSum_insert_le mass hpBS (a p)
      (fun F hF ↦ hcost p (Finset.mem_insert_self p S) F (fun h ↦ hpBS (hF h)))
    rw [Finset.union_insert, Finset.prod_insert hp, mul_assoc]
    exact hstep.trans (mul_le_mul_of_nonneg_left hS (by linarith [ha p (Finset.mem_insert_self p S)]))

/-- A term that reads at most one edited region contributes exactly its
single-region increment. The supports may contain held reads as well. -/
theorem sum_localized_changes_eq_sum_singletons {J : Type*} (terms : Finset J)
    (regions : Finset ι) (reads : J → Finset ι) (change : J → Finset ι → ℝ)
    (hlocal : ∀ j ∈ terms, ∀ M, change j M = change j (M ∩ reads j))
    (hzero : ∀ j ∈ terms, change j ∅ = 0)
    (hsingle : ∀ j ∈ terms, (regions ∩ reads j).card ≤ 1) :
    (∑ j ∈ terms, change j regions) = ∑ r ∈ regions, ∑ j ∈ terms, change j {r} := by
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  by_cases he : regions ∩ reads j = ∅
  · rw [hlocal j hj regions, he, hzero j hj]
    symm
    apply sum_eq_zero
    intro r hr
    have hr' : r ∉ reads j := by
      intro h
      have hm := mem_inter.mpr ⟨hr, h⟩
      rw [he] at hm
      exact notMem_empty _ hm
    rw [hlocal j hj {r}, singleton_inter_of_notMem hr', hzero j hj]
  · have hc : (regions ∩ reads j).card = 1 := by
      have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
      have hh := hsingle j hj
      omega
    obtain ⟨r, hr⟩ := card_eq_one.mp hc
    have hmem := mem_inter.mp (hr.symm ▸ mem_singleton_self r)
    rw [hlocal j hj regions, hr]
    symm
    apply sum_eq_single_of_mem r hmem.1
    intro b hb hbr
    have hb' : b ∉ reads j := by
      intro h
      have hm := mem_inter.mpr ⟨hb, h⟩
      rw [hr] at hm
      exact hbr (mem_singleton.mp hm)
    rw [hlocal j hj {b}, singleton_inter_of_notMem hb', hzero j hj]

end FamilyInsertion

end Mettapedia.Combinatorics.PolymerGas
