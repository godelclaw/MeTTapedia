import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting covers whose parts can use different coordinates

A part of a cover is any predicate on test worlds. For each part choose
a family of permutations of the worlds. A uniform bound on the number
of successful permutations from each starting world controls the size
of this part. The families may be unrelated across parts. In particular
the part used by a world may depend on the entire world.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DynamicCover
open Finset
open scoped Classical

variable {Ω Γ S : Type*}

noncomputable def hits [Fintype Ω] (p : Ω → Prop) := (univ.filter p).card

theorem hits_sum [Fintype Ω] (p : Ω → Prop) :
    hits p = ∑ w, if p w then 1 else 0 := by
  simp [hits]

theorem hits_perm [Fintype Ω] (p : Ω → Prop) (e : Ω ≃ Ω) :
    hits (fun w => p (e w)) = hits p := by
  rw [hits_sum, hits_sum]
  exact Equiv.sum_comp e (fun w => if p w then 1 else 0)

theorem double_count [Fintype Γ] [Fintype Ω] (p : Ω → Prop) (turn : Γ → Ω ≃ Ω) :
    Fintype.card Γ * hits p = ∑ w, hits (fun g => p (turn g w)) := by
  calc
    _ = ∑ g, hits (fun w => p (turn g w)) := by simp [hits_perm]
    _ = _ := by simp only [hits_sum]; exact sum_comm

/-- A common counting measure with part-dependent experiments. -/
theorem experiment [Fintype Γ] [Fintype Ω] {p : Ω → Prop} (turn : Γ → Ω ≃ Ω)
    {k : ℕ} (limit : ∀ w, hits (fun g => p (turn g w)) ≤ k) :
    Fintype.card Γ * hits p ≤ Fintype.card Ω * k := by
  rw [double_count p turn]
  simpa using sum_le_sum (s := univ) (fun w _ => limit w)

theorem union_bound [Fintype Ω] (parts : Finset S) (p : S → Ω → Prop) (q : Ω → Prop)
    (covers : ∀ w, q w → ∃ s ∈ parts, p s w) :
    hits q ≤ ∑ s ∈ parts, hits (p s) := by
  have sub : (univ.filter q) ⊆ parts.biUnion (fun s => univ.filter (p s)) := by
    intro w hw
    obtain ⟨s, hs, hp⟩ := covers w (mem_filter.mp hw).2
    exact mem_biUnion.mpr ⟨s, hs, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
  exact (card_le_card sub).trans card_biUnion_le

/-- Covering just a subset of worlds gives a proportional bound.
Overlap and the cost of choosing the part do not enter. -/
theorem partial_bound [Fintype Ω] (parts : Finset S) (p : S → Ω → Prop)
    (q : Ω → Prop) (covers : ∀ w, q w → ∃ s ∈ parts, p s w)
    {b a : ℕ} (small : ∀ s ∈ parts, b * hits (p s) ≤ Fintype.card Ω * a) :
    b * hits q ≤ Fintype.card Ω * (parts.card * a) := by
  apply (Nat.mul_le_mul_left b (union_bound parts p q covers)).trans
  rw [Finset.mul_sum]
  simpa only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_left_comm (Fintype.card Ω)]
    using sum_le_sum small

theorem total_bound [Fintype Ω] [Nonempty Ω] (parts : Finset S) (p : S → Ω → Prop)
    (covers : ∀ w, ∃ s ∈ parts, p s w)
    {b a : ℕ} (small : ∀ s ∈ parts, b * hits (p s) ≤ Fintype.card Ω * a) :
    b ≤ parts.card * a := by
  have h := partial_bound parts p (fun _ => True) (fun w _ => covers w) small
  have e : hits (fun _ : Ω => True) = Fintype.card Ω := by simp [hits]
  rw [e, Nat.mul_comm b] at h
  exact Nat.le_of_mul_le_mul_left h Fintype.card_pos

/-- Each coordinate has one forbidden value, possibly depending
on the entire starting world. The action need not be free or faithful. -/
theorem forbidden [Fintype Ω] {p : Ω → Prop} {m q : ℕ}
    (turn : (Fin m → Fin (q+1)) → Ω ≃ Ω)
    (avoid : ∀ w, ∃ bad : Fin m → Fin (q+1),
      ∀ g, p (turn g w) → ∀ i, g i ≠ bad i) :
    (q+1)^m * hits p ≤ Fintype.card Ω * q^m := by
  suffices Fintype.card (Fin m → Fin (q+1)) * hits p ≤ Fintype.card Ω * q^m by
    simpa only [Fintype.card_fun, Fintype.card_fin] using this
  apply experiment turn
  intro w
  obtain ⟨bad, h⟩ := avoid w
  let choices := Fintype.piFinset fun i => univ.erase (bad i)
  have sub : (univ.filter fun g => p (turn g w)) ⊆ choices := by
    intro g hg
    exact Fintype.mem_piFinset.mpr fun i => mem_erase.mpr
      ⟨h g (mem_filter.mp hg).2 i, mem_univ _⟩
  exact (card_le_card sub).trans_eq (by simp [choices, card_erase_of_mem])

end Mettapedia.Combinatorics.WitnessRigidity.DynamicCover
