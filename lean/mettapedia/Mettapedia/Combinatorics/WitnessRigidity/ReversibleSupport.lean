import Mettapedia.Combinatorics.WitnessRigidity.ReversibleHistory
import Mathlib.GroupTheory.Index

/-!
# A maximal support moves without loss

A finite machine has only finitely many supports, even on an infinite
system. Enlarge the initial support to an inclusion-maximal one. If a
word moves this support into a larger set, apply a word for the inverse.
Maximality forces equality. The entire orbit of the maximal support thus
occurs among the supports of the original machine.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Reversible
open scoped Pointwise
open MulAction

variable {G X A W M : Type*} [Group G] [MulAction G X]
    {letter : A → G} {x : X} {K : Machine A W M} {s : Set X}

theorem exact_translate (gen : generates letter)
    (max : Maximal (· ∈ Set.range (support letter x K)) s) (g : G) :
    g • s ∈ Set.range (support letter x K) := by
  obtain ⟨u,hu⟩ := max.1
  obtain ⟨v,fwd⟩ := translate letter x K gen u g
  rw [hu] at fwd
  obtain ⟨w,back⟩ := translate letter x K gen v g⁻¹
  have sub : s ⊆ support letter x K w := by
    have le := (Set.smul_set_mono (a := g⁻¹) fwd).trans back
    simpa using le
  have rev := max.2 (Set.mem_range_self w) sub
  have le := Set.smul_set_mono (a := g) (back.trans rev)
  exact ⟨v,Set.Subset.antisymm (by simpa using le) fwd⟩

theorem maximal_support [Finite M] (gen : generates letter) (x : X) (K : Machine A W M) :
    ∃ s : Set X, x ∈ s ∧ orbit G s ⊆ Set.range (support letter x K) := by
  obtain ⟨s,sub,max⟩ := (Set.finite_range (support letter x K)).exists_le_maximal
    (Set.mem_range_self K.start)
  refine ⟨s,sub (start_mem ..),?_⟩
  rintro _ ⟨g,rfl⟩
  exact exact_translate gen max g

theorem orbit_embeds (sub : orbit G s ⊆ Set.range (support letter x K)) :
    Nonempty (↥(orbit G s) ↪ M) := by
  choose state eq using fun t : orbit G s => sub t.property
  refine ⟨⟨state,fun t u e => Subtype.ext ?_⟩⟩
  rw [← eq t,← eq u,e]

theorem index_bound [Finite M] (sub : orbit G s ⊆ Set.range (support letter x K)) :
    0 < (stabilizer G s).index ∧ (stabilizer G s).index ≤ Nat.card M := by
  obtain ⟨i⟩ := orbit_embeds sub
  let j := (orbitEquivQuotientStabilizer G s).symm.toEmbedding.trans i
  let _ : Finite (G ⧸ stabilizer G s) := Finite.of_injective _ j.injective
  rw [Subgroup.index_eq_card]
  exact ⟨Nat.card_pos,Nat.card_le_card_of_injective _ j.injective⟩

end Mettapedia.Combinatorics.WitnessRigidity.Reversible
