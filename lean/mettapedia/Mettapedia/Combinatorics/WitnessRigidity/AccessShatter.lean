import Mathlib.Combinatorics.SetFamily.Shatter
import Mettapedia.Combinatorics.WitnessRigidity.AccessCapacity

/-!
# Shattering forces disjoint families of compatible labels

If a transcript fibre realizes every pattern on a cheap query set T,
then the original promise contains one point per pattern, all with the
same responses on T as functions of the label. Their full extension
sets are pairwise disjoint. They need not share a transcript on the
promise.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Access

variable {X I C H Y K : Type*} [Field K] [Fintype I] [DecidableEq I] [DecidableEq C]
  [Fintype H] [DecidableEq Y] {V : Set (Finset I → K)}
  {target : I → Finset I → Y} {c : Finset I → C} {read : I → C → H → Y}
  {S : Set (Finset I)} {n a b s : ℕ}

def Reveals (target : I → Finset I → Y) : Prop :=
  ∀ i x y, target i x = target i y → (i ∈ x ↔ i ∈ y)

def Packs (S : Set X) (A : X → Finset H) (r : ℕ) :=
  ∃ x : Fin r → X, (∀ j, x j ∈ S) ∧ Pairwise (fun i j => Disjoint (A (x i)) (A (x j)))

def fibre (c : Finset I → C) (v : C) := univ.filter (fun x => c x = v)

def volume (I : Type*) [Fintype I] [DecidableEq I] (s : ℕ) :=
  #{u : Finset I | #u ≤ s}

theorem Costs.packs (p : Costs V target c read a b) (full : Complete V n S)
    (reveal : Reveals target) {v : C} {T : Finset I}
    (sh : (fibre c v).Shatters T) (small : #T * (a+b) ≤ n) :
    Packs S (choices target c read univ) (2^#T) := by
  let f := Fintype.equivFinOfCardEq (α := ↥T.powerset) (by rw [Fintype.card_coe,card_powerset] : Fintype.card ↥T.powerset = 2^#T)
  have pick (i : Fin (2^#T)) : ∃ y ∈ S, ∀ j ∈ T,
      (j ∈ y ↔ j ∈ (f.symm i).val) ∧ read j (c y) = read j v := by
    obtain ⟨x,hx,t⟩ := sh (mem_powerset.mp (f.symm i).property)
    obtain ⟨y,hy,r⟩ := p.realize full T small x
    refine ⟨y,hy,fun j hj => ?_⟩
    obtain ⟨ht,hd⟩ := Prod.mk.inj (r j hj)
    exact ⟨(reveal j y x ht).trans (by rw [← t,mem_inter,and_iff_right hj]),
      by rw [hd,(mem_filter.mp hx).2]⟩
  choose x valid props using pick
  refine ⟨x,valid,fun i j ne => disjoint_left.mpr ?_⟩
  intro h hi hj
  apply ne
  apply f.symm.injective
  ext l
  by_cases m : l ∈ T
  · obtain ⟨li,ri⟩ := props i l m
    obtain ⟨lj,rj⟩ := props j l m
    rw [← li,← lj]
    apply reveal
    have ok {x} (hx : h ∈ choices target c read univ x) : read l (c x) h = target l x := by
      unfold choices at hx
      simp only [mem_filter] at hx
      exact hx.2 l (mem_univ _)
    rw [← ok hi,← ok hj,ri,rj]
  exact iff_of_false (fun a => m (mem_powerset.mp (f.symm i).property a))
    (fun a => m (mem_powerset.mp (f.symm j).property a))

theorem Costs.sauer (p : Costs V target c read a b) (full : Complete V n S)
    (reveal : Reveals target) (few : ¬ Packs S (choices target c read univ) (2^(s+1)))
    (small : (s+1)*(a+b) ≤ n) :
    2^Fintype.card I ≤ #(univ.image c) * volume I s := by
  rw [mul_comm,← Fintype.card_finset,← card_univ]
  refine card_le_mul_card_image_of_maps_to (f := c) (fun x hx => mem_image_of_mem c hx) _
    fun v _ => (card_le_card_shatterer (fibre c v)).trans (card_le_card ?_)
  intro U hu
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra! h
  obtain ⟨T,ht,eq⟩ := exists_subset_card_eq h
  apply few
  have claim := p.packs full reveal ((mem_shatterer.mp hu).mono_right ht) (by rwa [eq])
  rwa [eq] at claim

end Mettapedia.Combinatorics.WitnessRigidity.Access
