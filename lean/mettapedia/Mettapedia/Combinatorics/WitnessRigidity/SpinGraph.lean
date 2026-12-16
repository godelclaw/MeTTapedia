import Mettapedia.Combinatorics.WitnessRigidity.Leaves

/-!
# From local stars and cliques to a global signed clique

Delete any two vertices. Suppose each remaining graph is either a
signed clique with constant triangle product or a star with one or
two centers, where edges between centers are optional. Then the whole
graph must be such a clique. A vertex with three neighbors sees every
vertex with at most two neighbors. Deleting pairs forces at least three
vertices of the first kind, ruling out the second kind.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Spin
open scoped symmDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i j k : ι} {x : Finset ι}
variable {f g : Finset ι → F} {A B : ι → ι → F} {e : F} {S T : Finset ι}

section Graph
omit [Fintype ι]

def Hub (A : ι → ι → F) (S : Finset ι) (i : ι) := 2 < (S.filter fun j => A i j ≠ 0).card

/-- All edges have nonzero weight, and all triangle products agree. -/
def Clique (A : ι → ι → F) (S : Finset ι) : Prop :=
  ∃ e : F, e ≠ 0 ∧ ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → j ≠ k → i ≠ k →
    A i j * A i k * A j k = e

structure Patch (A : ι → ι → F) (S : Finset ι) : Prop where
  exists_hub : ∃ i ∈ S, Hub A S i
  edge : ∀ i ∈ S, ∀ j ∈ S, Hub A S i → ¬ Hub A S j → A i j ≠ 0
  robust : ∀ i ∈ S, Hub A S i → 5 ≤ (S.filter fun j => A i j ≠ 0).card
  dense : (∀ i ∈ S, Hub A S i) → Clique A S

omit [DecidableEq ι] in
theorem Hub.mono (h : Hub A S i) (sub : S ⊆ T) : Hub A T i :=
  h.trans_le (card_le_card (filter_subset_filter _ sub))

omit [DecidableEq ι] in
theorem Hub.three (h : Hub A S i) :
    ∃ U, U.card = 3 ∧ U ⊆ S ∧ ∀ j ∈ U, A i j ≠ 0 := by
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq (s := S.filter fun j => A i j ≠ 0)
    (n := 3) h
  exact ⟨U,hc,hu.trans (filter_subset _ _),fun _ h => (mem_filter.mp (hu h)).2⟩

omit [DecidableEq ι] in
theorem hub_of_three {U : Finset ι} (h : U.card = 3) (hu : U ⊆ S)
    (e : ∀ j ∈ U, A i j ≠ 0) : Hub A S i := by
  have sub : U ⊆ S.filter fun j => A i j ≠ 0 :=
    fun j hj => mem_filter.mpr ⟨hu hj,e j hj⟩
  exact lt_of_lt_of_le (by omega : 2 < U.card) (card_le_card sub)

omit [DecidableEq ι] in
theorem Patch.congr (p : Patch A S) (e : ∀ i ∈ S, ∀ j ∈ S, A i j = B i j) :
    Patch B S := by
  have eq (i) (hi : i ∈ S) : Hub A S i ↔ Hub B S i := by
    have h : (S.filter fun j => A i j ≠ 0) = S.filter fun j => B i j ≠ 0 :=
      filter_congr fun j hj => by rw [e i hi j hj]
    rw [Hub,Hub,h]
  obtain ⟨i,hi,h⟩ := p.exists_hub
  refine ⟨⟨i,hi,(eq i hi).mp h⟩,?_,?_,?_⟩
  · intro j hj k hk hj' hk'
    rw [← e j hj k hk]
    exact p.edge j hj k hk ((eq j hj).mpr hj') (mt (eq k hk).mp hk')
  · intro j hj hj'
    rw [show (S.filter fun k => B j k ≠ 0) = S.filter fun k => A j k ≠ 0 from
      filter_congr fun k hk => by rw [e j hj k hk]]
    exact p.robust j hj ((eq j hj).mpr hj')
  · intro all
    obtain ⟨a,ha,cl⟩ := p.dense (fun j hj => (eq j hj).mpr (all j hj))
    refine ⟨a,ha,?_⟩
    intro i hi j hj k hk ij jk ik
    rw [← e i hi j hj,← e i hi k hk,← e j hj k hk]
    exact cl i hi j hj k hk ij jk ik

theorem avoid_pair (h : 9 ≤ S.card) (u : T ⊆ S) (t : T.card ≤ 6) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ T ⊆ S \ {i,j} := by
  have b : S.card ≤ (S \ T).card + T.card := card_le_card_sdiff_add_card
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (show 1 < (S \ T).card by omega)
  obtain ⟨is,ni⟩ := mem_sdiff.mp hi
  obtain ⟨js,nj⟩ := mem_sdiff.mp hj
  refine ⟨i,is,j,js,ij,fun k hk => mem_sdiff.mpr ⟨u hk,?_⟩⟩
  simp only [mem_insert,mem_singleton]
  rintro (rfl|rfl)
  · contradiction
  · contradiction

def Covered (A : ι → ι → F) (S : Finset ι) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Patch A (S \ {i,j})

theorem Covered.has_hub (p : Covered A S) (big : 9 ≤ S.card) (u : T ⊆ S) (t : T.card ≤ 2) :
    ∃ i ∈ S, i ∉ T ∧ Hub A S i := by
  have b : S.card ≤ (S \ T).card + T.card := card_le_card_sdiff_add_card
  have d : 2 - T.card ≤ (S \ T).card := by omega
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq d
  have e : (T ∪ U).card = 2 := by
    rw [card_union_of_disjoint (disjoint_sdiff_self_right.mono_right hu),hc]
    omega
  obtain ⟨i,j,ij,h⟩ := card_eq_two.mp e
  have hs : ({i,j} : Finset ι) ⊆ S := h ▸ union_subset u (hu.trans sdiff_subset)
  obtain ⟨k,hk,hb⟩ := (p i (hs (by simp)) j (hs (by simp)) ij).exists_hub
  rw [← h] at hk hb
  obtain ⟨hk,hn⟩ := mem_sdiff.mp hk
  exact ⟨k,hk,fun he => hn (mem_union_left _ he),hb.mono sdiff_subset⟩

theorem Covered.edge (p : Covered A S) (big : 9 ≤ S.card)
    (hi : i ∈ S) (hj : j ∈ S) (h : Hub A S i) (l : ¬ Hub A S j) : A i j ≠ 0 := by
  obtain ⟨U,hc,hu,e⟩ := h.three
  have sub : insert i (insert j U) ⊆ S := insert_subset hi (insert_subset hj hu)
  have size : (insert i (insert j U)).card ≤ 6 := by
    have := card_insert_le j U
    have := card_insert_le i (insert j U)
    omega
  obtain ⟨a,ha,b,hb,ab,sub⟩ := avoid_pair big sub size
  obtain ⟨hi,hj,hs⟩ := (show i ∈ S \ {a,b} ∧ j ∈ S \ {a,b} ∧ U ⊆ S \ {a,b} by
    simpa only [insert_subset_iff] using sub)
  exact (p a ha b hb ab).edge i hi j hj (hub_of_three hc hs e)
    (fun h => l (h.mono sdiff_subset))

theorem Covered.all_hubs (p : Covered A S) (big : 9 ≤ S.card)
    (symm : ∀ i j, A i j = A j i) (hi : i ∈ S) : Hub A S i := by
  classical
  let T := S.filter fun k => Hub A S k
  have large : 2 < T.card := by
    by_contra! h
    obtain ⟨j,hj,hj',hu⟩ := p.has_hub big (filter_subset _ _) h
    exact hj' (mem_filter.mpr ⟨hj,hu⟩)
  by_contra hn
  have sub : T ⊆ S.filter fun j => A i j ≠ 0 := by
    intro j hj
    obtain ⟨hj,hu⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj,by rw [symm]; exact p.edge big hj hi hu hn⟩
  exact hn (large.trans_le (card_le_card sub))

theorem Covered.robust (p : Covered A S) (big : 9 ≤ S.card)
    (hi : i ∈ S) (h : Hub A S i) : 5 ≤ (S.filter fun j => A i j ≠ 0).card := by
  obtain ⟨U,hc,hu,e⟩ := h.three
  have size : (insert i U).card ≤ 6 := by have := card_insert_le i U; omega
  obtain ⟨a,ha,b,hb,ab,sub⟩ := avoid_pair big (insert_subset hi hu) size
  obtain ⟨hi,hs⟩ := insert_subset_iff.mp sub
  exact ((p a ha b hb ab).robust i hi (hub_of_three hc hs e)).trans
    (card_le_card (filter_subset_filter _ sdiff_subset))

theorem Covered.local_clique (p : Covered A S) (big : 9 ≤ S.card)
    (symm : ∀ i j, A i j = A j i) (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) :
    Clique A (S \ {i,j}) := by
  apply (p i hi j hj ne).dense
  intro k hk
  have hs := (mem_sdiff.mp hk).1
  have h := p.robust big hs (p.all_hubs big symm hs)
  let T := S.filter fun l => A k l ≠ 0
  have b : T.card ≤ (T \ {i,j}).card + 2 :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left card_le_two _)
  have he : T \ {i,j} = (S \ {i,j}).filter fun l => A k l ≠ 0 := by
    ext; simp [T,and_comm,and_assoc]
  change 5 ≤ T.card at h
  unfold Hub
  rw [← he]
  omega

theorem Covered.clique (p : Covered A S) (big : 9 ≤ S.card)
    (symm : ∀ i j, A i j = A j i) : Clique A S := by
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := two_lt_card_iff.mp (show 2 < S.card by omega)
  let U : Finset ι := {i,j,k}
  have sub : U ⊆ S := insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))
  have uc : U.card ≤ 3 := card_le_three
  have read (T : Finset ι) (u : U ⊆ T) {c : F}
      (h : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i ≠ j → j ≠ k → i ≠ k → A i j * A i k * A j k = c) :
      A i j * A i k * A j k = c :=
    h i (u (by simp [U])) j (u (by simp [U])) k (u (by simp [U])) ij jk ik
  refine ⟨A i j * A i k * A j k,?_,?_⟩
  · obtain ⟨a,ha,b,hb,ab,s⟩ := avoid_pair big sub (by omega)
    obtain ⟨c,hc,e⟩ := p.local_clique big symm ha hb ab
    rwa [read _ s e]
  intro d hd r hr t ht dr rt dt
  have s : insert d (insert r (insert t U)) ⊆ S :=
    insert_subset hd (insert_subset hr (insert_subset ht sub))
  have sz : (insert d (insert r (insert t U))).card ≤ 6 := by
    have := card_insert_le t U
    have := card_insert_le r (insert t U)
    have := card_insert_le d (insert r (insert t U))
    omega
  obtain ⟨a,ha,b,hb,ab,u⟩ := avoid_pair big s sz
  simp only [insert_subset_iff] at u
  obtain ⟨c,_,e⟩ := p.local_clique big symm ha hb ab
  rw [read _ u.2.2.2 e]
  exact e d u.1 r u.2.1 t u.2.2.1 dr rt dt

end Graph

end Spin
end Mettapedia.Combinatorics.WitnessRigidity
