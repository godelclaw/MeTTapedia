import Mettapedia.Combinatorics.WitnessRigidity.SpinGraph

/-!
# Two shapes of a light contraction

A vanishing contraction forces all remaining active vertices to be
connected to both endpoints of the contracted pair and to no other
vertices. A signed clique is the dense alternative. Both give patches
even after deleting the merged vertex.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Spin
open scoped symmDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i j k : ι} {x : Finset ι}
variable {f g : Finset ι → F} {A B : ι → ι → F} {e : F} {S T : Finset ι}

structure Star (A : ι → ι → F) (i j : ι) : Prop where
  ne : i ≠ j
  left : i ∈ vertices A
  right : j ∈ vertices A
  edge : ∀ k ∈ outside A i j, A i k ≠ 0 ∧ A j k ≠ 0
  rest : ∀ k ∈ outside A i j, ∀ l ∈ outside A i j, A k l = 0

theorem Quadratic.star (q : Quadratic f A) (hi : i ∈ vertices A) (hj : j ∈ vertices A)
    (ne : i ≠ j) (he : e ≠ 0) (h : weight (contract f A i j e) = 0) :
    Star A i j := by
  have z := (q.contracted ne e).zero_matrix h
  have rest (k l) (ki : k ≠ i) (kj : k ≠ j) (li : l ≠ i) (lj : l ≠ j) : A k l = 0 :=
    (merge_rest ki kj li lj q.diag).symm.trans (z k l)
  constructor
  · exact ne
  · exact hi
  · exact hj
  · intro k hk
    obtain ⟨hk,ki,kj⟩ := mem_outside.mp hk
    have link := z j k
    rw [merge_kept ne ki kj] at link
    have ix : A i k ≠ 0 := by
      intro hx
      rw [hx,mul_zero,add_zero] at link
      obtain ⟨l,hl⟩ := mem_vertices.mp hk
      rw [q.symm k l] at hl
      by_cases li : l = i
      · exact hl (li.symm ▸ hx)
      by_cases lj : l = j
      · exact hl (lj.symm ▸ link)
      exact hl (rest l k li lj ki kj)
    exact ⟨ix,fun hjk => (mul_ne_zero he ix) (by rwa [hjk,zero_add] at link)⟩
  · intro k hk l hl
    obtain ⟨_,ki,kj⟩ := mem_outside.mp hk
    obtain ⟨_,li,lj⟩ := mem_outside.mp hl
    exact rest k l ki kj li lj

theorem Star.many (s : Star A i j) (big : 7 ≤ (vertices A).card) :
    5 ≤ (active (A i)).card := by
  have sub : outside A i j ⊆ active (A i) :=
    fun k hk => mem_filter.mpr ⟨mem_univ _,(s.edge k hk).1⟩
  have := outside_size A i j
  exact le_trans (by omega) (card_le_card sub)

theorem Star.patch (s : Star A i j)
    (big : 7 ≤ S.card) (sub : S ⊆ vertices A) (sup : vertices A ⊆ insert k S) :
    Patch A S := by
  let L := S \ {i,j}
  have lo : 5 ≤ L.card := by
    have h : S.card ≤ L.card + 2 :=
      card_le_card_sdiff_add_card.trans (Nat.add_le_add_left card_le_two _)
    omega
  have ls : L ⊆ outside A i j := sdiff_subset_sdiff sub (Subset.refl _)
  have leaf (a) (ha : a ∈ L) : ¬ Hub A S a := by
    have le : (S.filter fun b => A a b ≠ 0) ⊆ ({i,j} : Finset ι) := by
      intro b hb
      obtain ⟨hb,e⟩ := mem_filter.mp hb
      by_contra hn
      exact e (s.rest _ (ls ha) _ (ls (mem_sdiff.mpr ⟨hb,hn⟩)))
    exact not_lt_of_ge ((card_le_card le).trans card_le_two)
  have high (a) (ha : a ∈ ({i,j} : Finset ι)) (b) (hb : b ∈ L) : A a b ≠ 0 := by
    rcases (show a = i ∨ a = j by simpa using ha) with rfl|rfl
    · exact (s.edge b (ls hb)).1
    · exact (s.edge b (ls hb)).2
  have strong (a) (ha : a ∈ ({i,j} : Finset ι)) : 5 ≤ (S.filter fun b => A a b ≠ 0).card :=
    lo.trans (card_le_card (fun b hb => mem_filter.mpr ⟨(mem_sdiff.mp hb).1,high a ha b hb⟩))
  have centers (a) (ha : a ∈ S) : Hub A S a ↔ a ∈ ({i,j} : Finset ι) := by
    constructor
    · exact fun h => by by_contra hn; exact leaf a (mem_sdiff.mpr ⟨ha,hn⟩) h
    · intro h
      exact lt_of_lt_of_le (by decide : 2 < 5) (strong a h)
  constructor
  · rcases mem_insert.mp (sup s.left) with h|h
    · have hj : j ∈ S := (mem_insert.mp (sup s.right)).resolve_left
        (fun e => s.ne (h.trans e.symm))
      exact ⟨j,hj,(centers j hj).mpr (by simp)⟩
    exact ⟨i,h,(centers i h).mpr (by simp)⟩
  · intro a ha b hb ha' hb'
    exact high a ((centers a ha).mp ha') b
      (mem_sdiff.mpr ⟨hb,mt (centers b hb).mpr hb'⟩)
  · exact fun a ha h => strong a ((centers a ha).mp h)
  · intro h
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < L.card by omega)
    exact (leaf a ha (h a (mem_sdiff.mp ha).1)).elim

section CliqueProperties
omit [Fintype ι]

omit [DecidableEq ι] in
theorem Clique.subset (c : Clique A S) (h : T ⊆ S) : Clique A T := by
  obtain ⟨e,he,t⟩ := c
  exact ⟨e,he,fun i hi j hj k hk => t i (h hi) j (h hj) k (h hk)⟩

theorem Clique.edge (c : Clique A S) (big : 3 ≤ S.card) (hi : i ∈ S) (hj : j ∈ S)
    (ne : i ≠ j) : A i j ≠ 0 := by
  have b : S.card ≤ (S \ {i,j}).card + 2 :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left card_le_two _)
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (S \ {i,j}).card by omega)
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hk
  obtain ⟨e,he,t⟩ := c
  intro hn
  apply he
  rw [← t i hi j hj k hk.1 ne (Ne.symm hk.2.2) (Ne.symm hk.2.1),hn,zero_mul,zero_mul]

theorem Clique.patch (c : Clique A S) (big : 7 ≤ S.card) : Patch A S := by
  have strong (i) (hi : i ∈ S) : 5 ≤ (S.filter fun j => A i j ≠ 0).card := by
    have h : S.erase i ⊆ S.filter fun j => A i j ≠ 0 :=
      fun j hj => mem_filter.mpr ⟨(mem_erase.mp hj).2,c.edge (by omega) hi
        (mem_erase.mp hj).2 (Ne.symm (mem_erase.mp hj).1)⟩
    exact le_trans (by rw [card_erase_of_mem hi]; omega) (card_le_card h)
  have all (i) (hi : i ∈ S) : Hub A S i := lt_of_lt_of_le (by decide : 2 < 5) (strong i hi)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  exact ⟨⟨i,hi,all i hi⟩,fun _ _ j hj _ hn => (hn (all j hj)).elim,
    fun j hj _ => strong j hj,fun _ => c⟩

end CliqueProperties

end Spin
end Mettapedia.Combinatorics.WitnessRigidity
