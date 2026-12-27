import Mettapedia.Combinatorics.WitnessRigidity.RootPackingSupply

/-!
# Counting reach plus deletions, with the counted set allowed to change
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RootPacking
open Finset
open scoped Classical

variable {X I : Type*}

noncomputable section

def Fault (root : I → X) (J : Finset I) (D : Finset X) :=
  D.card < J.card ∧ ∀ i, root i ∉ D

/-- Root vertices cannot be used as intermediate vertices.
An initial root and its accessible set count together. -/
def Draw (root : I → X) (R : X → X → Prop) (J : Finset I) (D : Finset X) (x : X) :=
  ∃ i ∈ J, ∃ S, Built R (root i) S ∧ x ∈ S ∧ Disjoint D S ∧
    ∀ j, root j ∈ S → j = i

variable {root : I → X} {R : X → X → Prop} {A : Parts I X}
    {J : Finset I} {S D U : Finset X} {u : I → ℕ} {x : X} {i : I}

theorem Region.fault {h : Function.Injective root}
    (p : Region (paths h R) J A U) : Fault root J (U \ J.biUnion A) := by
  refine ⟨p.small,fun i hi => ?_⟩
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
  have hj := p.roots i ha
  exact hb (mem_biUnion.mpr ⟨i,hj,Built.fixed (p.ok i hj)⟩)

theorem Region.closed {h : Function.Injective root}
    (p : Region (paths h R) J A U)
    (hi : i ∈ J) (hs : Built R (root i) S) (hd : Disjoint (U \ J.biUnion A) S)
    (hr : ∀ j, root j ∈ S → j = i) : S ⊆ U := by
  have he : root i ∈ U :=
    p.inside (mem_biUnion.mpr ⟨i,hi,Built.fixed (p.ok i hi)⟩)
  induction hs with
  | start => exact singleton_subset_iff.mpr he
  | @add V a b _ ha hab ih =>
    have hv := ih (disjoint_insert_right.mp hd).2 (fun j hj => hr j (mem_insert_of_mem hj))
    refine insert_subset ?_ hv
    by_cases hn : ∀ j, b ≠ root j
    · have h₀ : a ∈ J.biUnion A := by
        by_contra ho
        exact disjoint_left.mp (disjoint_insert_right.mp hd).2
          (mem_sdiff.mpr ⟨hv ha,ho⟩) ha
      obtain ⟨j,hj,hx⟩ := mem_biUnion.mp h₀
      exact p.block _ hj b hn (Built.add (p.ok _ hj) hx hab)
    · push Not at hn
      obtain ⟨j,hj⟩ := hn
      subst b
      rwa [hr j (mem_insert_self _ _)]

variable [Fintype X]

def pool (root : I → X) (R : X → X → Prop) (J : Finset I) (D : Finset X) :=
  univ.filter (fun x => x ∈ D ∨ Draw root R J D x)

def Supply (root : I → X) (R : X → X → Prop) (u : I → ℕ) :=
  ∀ ⦃J D⦄, Fault root J D → ∑ i ∈ J, u i ≤ (pool root R J D).card

/-- The order of the cardinality and the intersection matters. -/
def core (root : I → X) (R : X → X → Prop) (J : Finset I) :=
  univ.filter (fun x => ∀ D, Fault root J D → x ∈ pool root R J D)

def FixedSupply (root : I → X) (R : X → X → Prop) (u : I → ℕ) :=
  ∀ J, J.Nonempty → ∑ i ∈ J, u i ≤ (core root R J).card

theorem FixedSupply.relax (s : FixedSupply root R u) : Supply root R u := by
  intro J D hd
  refine (s J (card_pos.mp (Nat.zero_lt_of_lt hd.1))).trans (card_le_card ?_)
  exact fun _ hx => (mem_filter.mp hx).2 _ hd

theorem Supply.localSupply (s : Supply root R u) (h : Function.Injective root) :
    LocalSupply (paths h R) u := by
  intro J A U p _
  refine (s p.fault).trans (card_le_card ?_)
  intro x hx
  rcases (mem_filter.mp hx).2 with hd|⟨i,hi,S,hs,hx,hd,hr⟩
  · exact (mem_sdiff.mp hd).1
  · exact p.closed hi hs hd hr hx

theorem Supply.partition [Fintype I] (s : Supply root R u) (h : Function.Injective root)
    (hu : ∀ i, 0 < u i) (hs : ∑ i, u i = Fintype.card X) :
    ∃ P, Pack (paths h R) u P ∧ univ.biUnion P = univ := by
  obtain ⟨P,p⟩ := (s.localSupply h).exact_sizes hu
  exact ⟨P,p,eq_of_subset_of_card_le (subset_univ _) (by rw [p.card,card_univ,hs])⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.RootPacking
