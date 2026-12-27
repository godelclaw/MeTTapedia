import Mettapedia.Combinatorics.WitnessRigidity.SchurMergeDisjoint

/-!
# A dimension bound for an arbitrary disjoint family of pure contractions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

/-- Every merged block pays for all but one of its columns. The ranks charged
to the two factors are measured on an arbitrary set of untouched positions. -/
theorem merge_bound (a : Full A) (b : Full B) (h : Connected (A*B))
    (F : Finset (Finset I)) (ok : ∀ s ∈ F, Block w s A B)
    (apart : ∀ s ∈ F, ∀ t ∈ F, s ≠ t → Disjoint s t)
    (away : ∀ s ∈ F, Disjoint s u) :
    dim A u + dim B u + ∑ s ∈ F, (s.card - 1) ≤ Rank (A*B) + 1 := by
  induction F using Finset.induction_on generalizing A B with
  | empty =>
    rw [sum_empty,add_zero]
    exact (Nat.add_le_add (dim_le A _) (dim_le B _)).trans (growth a h)
  | @insert s F n ih =>
    have k := ok s (mem_insert_self _ _)
    obtain ⟨l,r,p⟩ := k.pure
    have d := away s (mem_insert_self _ _)
    have dis (t) (ht : t ∈ F) : Disjoint s t :=
      apart s (mem_insert_self _ _) t (mem_insert_of_mem ht) (fun e => n (e.symm ▸ ht))
    obtain ⟨a',b'⟩ := k.full p a b
    have cmp := ih a' b' (k.connected p a b h)
      (fun t ht => (ok t (mem_insert_of_mem ht)).keep (dis t ht) p)
      (fun t ht v hv => apart t (mem_insert_of_mem ht) v (mem_insert_of_mem hv))
      (fun t ht => away t (mem_insert_of_mem ht))
    have ea : dim (shrink l s A) u = dim A u := congrArg Rank (part_other l A d)
    have eb : dim (shrink r s B) u = dim B u := congrArg Rank (part_other r B d)
    rw [ea,eb] at cmp
    rw [sum_insert n]
    have eq := k.drop p
    have ne := card_pos.mpr k.yes
    omega

theorem Block.bound (m : Block w s A B) (a : Full A) (b : Full B) (h : Connected (A*B))
    (d : Disjoint s u) :
    dim A u + dim B u + (s.card - 1) ≤ Rank (A*B) + 1 := by
  simpa only [sum_singleton] using merge_bound (w := w) a b h {s}
    (by simpa using m) (by simp) (u := u) (by simpa using d)

theorem Block.two (m : Block w s A B) (k : Block w t A B) (a : Full A) (b : Full B)
    (h : Connected (A*B)) (d : Disjoint s t) (du : Disjoint s u) (eu : Disjoint t u) :
    dim A u + dim B u + (s.card - 1) + (t.card - 1) ≤ Rank (A*B) + 1 := by
  obtain ⟨l,r,p⟩ := m.pure
  obtain ⟨a',b'⟩ := m.full p a b
  have cmp := (k.keep d p).bound a' b' (m.connected p a b h) eu
  have ea : dim (shrink l s A) u = dim A u := congrArg Rank (part_other l A du)
  have eb : dim (shrink r s B) u = dim B u := congrArg Rank (part_other r B du)
  rw [ea,eb] at cmp
  have eq := m.drop p
  have ne := card_pos.mpr m.yes
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
