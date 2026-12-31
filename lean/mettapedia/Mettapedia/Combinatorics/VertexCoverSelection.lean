import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Local counts for a minimum vertex cover

A subset of a minimum vertex cover of a bipartite graph has at
least as many distinct neighbours outside the cover. For vertices
representing disjoint cells this yields a local two-to-one count.
-/

set_option autoImplicit false
noncomputable section
open Finset SimpleGraph
open scoped Classical

namespace Mettapedia.Combinatorics.VertexCoverSelection

variable {V X : Type*}

variable (G : SimpleGraph V)

/-- The subgraph with only edges internal to the selected set. -/
def restricted (L : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ L ∧ y ∈ L
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private theorem exists_minimum (L : Finset V) :
    ∃ J ⊆ L, (restricted G L).IsVertexCover J ∧
      ∀ K ⊆ L, (restricted G L).IsVertexCover K → J.card ≤ K.card := by
  let T := L.powerset.filter fun J : Finset V => (restricted G L).IsVertexCover J
  have ht : L ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),fun _ _ h => Or.inl h.2.1⟩
  obtain ⟨J,hj,hm⟩ := exists_min_image T Finset.card ⟨L,ht⟩
  exact ⟨J, mem_powerset.mp (mem_filter.mp hj).1,(mem_filter.mp hj).2,
    fun K hk h => hm K (mem_filter.mpr ⟨mem_powerset.mpr hk,h⟩)⟩

def minimum (L : Finset V) := (exists_minimum G L).choose

lemma minimum_subset (L : Finset V) : minimum G L ⊆ L :=
  (exists_minimum G L).choose_spec.1

lemma covers (L : Finset V) : (restricted G L).IsVertexCover (minimum G L) :=
  (exists_minimum G L).choose_spec.2.1

lemma minimum_le (L K : Finset V) (hk : K ⊆ L)
    (h : (restricted G L).IsVertexCover K) : (minimum G L).card ≤ K.card :=
  (exists_minimum G L).choose_spec.2.2 K hk h

variable [DecidableEq V]

def outside (L S : Finset V) :=
  (L \ minimum G L).filter fun y => ∃ x ∈ S, G.Adj x y

lemma outside_mem {L S : Finset V} {y : V} :
    y ∈ outside G L S ↔ y ∈ L ∧ y ∉ minimum G L ∧ ∃ x ∈ S, G.Adj x y := by
  simp only [outside,mem_filter,mem_sdiff,and_assoc]

private lemma outside_independent {L S : Finset V} (hs : S ⊆ minimum G L)
    (hi : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    S.card ≤ (outside G L S).card := by
  let K := (minimum G L \ S) ∪ outside G L S
  have hk : K ⊆ L := union_subset (sdiff_subset.trans (minimum_subset G L))
    ((filter_subset _ _).trans sdiff_subset)
  have he : (restricted G L).IsVertexCover K := by
    intro x y h
    obtain hx|hy := covers G L h
    · by_cases hxs : x ∈ S
      · have hys : y ∉ S := fun hy => hi x hxs y hy h.1
        right
        by_cases hy : y ∈ minimum G L
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hy,hys⟩)
        exact mem_union_right _ ((outside_mem G).mpr ⟨h.2.2,hy,x,hxs,h.1⟩)
      exact Or.inl (mem_union_left _ (mem_sdiff.mpr ⟨hx,hxs⟩))
    · by_cases hys : y ∈ S
      · have hxs : x ∉ S := fun hx => hi y hys x hx h.1.symm
        left
        by_cases hx : x ∈ minimum G L
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hxs⟩)
        exact mem_union_right _ ((outside_mem G).mpr ⟨h.2.1,hx,y,hys,h.1.symm⟩)
      exact Or.inr (mem_union_left _ (mem_sdiff.mpr ⟨hy,hys⟩))
  have hm := (minimum_le G L K hk he).trans (card_union_le _ _)
  rw [card_sdiff_of_subset hs] at hm
  have := card_le_card hs
  omega


theorem outside_card {L S : Finset V} (hs : S ⊆ minimum G L)
    {b : V → Bool} (hb : ∀ x y, G.Adj x y → b x ≠ b y) :
    S.card ≤ (outside G L S).card := by
  let R := S.filter fun x => b x = true
  let T := S.filter fun x => ¬ b x = true
  have hr : R ⊆ S := filter_subset _ _
  have ht : T ⊆ S := filter_subset _ _
  have hr' := outside_independent G (hr.trans hs) (by
    intro x hx y hy h
    exact hb x y h (((mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm))
  have ht' := outside_independent G (ht.trans hs) (by
    intro x hx y hy h
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    exact hb x y h (by grind))
  have hd : Disjoint (outside G L R) (outside G L T) := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    obtain ⟨_,_,x,hx,h⟩ := (outside_mem G).mp hy
    obtain ⟨_,_,z,hz,h'⟩ := (outside_mem G).mp hy'
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hz).2
    have := hb x y h
    have := hb z y h'
    grind
  have hm {A : Finset V} (ha : A ⊆ S) : outside G L A ⊆ outside G L S := by
    intro y hy
    obtain ⟨h₁,h₂,x,hx,h⟩ := (outside_mem G).mp hy
    exact (outside_mem G).mpr ⟨h₁,h₂,x,ha hx,h⟩
  have hx : R.card + T.card = S.card := card_filter_add_card_filter_not _
  rw [← hx]
  exact (Nat.add_le_add hr' ht').trans
    ((card_union_of_disjoint hd).symm.le.trans (card_le_card (union_subset (hm hr) (hm ht))))

variable [Fintype V] [DecidableEq X] (cell : V → Finset X) (B : Finset X)

def light := univ.filter (fun v => (cell v ∩ B).card = 1)
def heavy := univ.filter (fun v => 2 ≤ (cell v ∩ B).card)

def select := heavy cell B ∪ minimum G (light cell B)

/-- A missed edge sees at most one marked input among its endpoint cells. -/
theorem missed {x y : V} (h : G.Adj x y) (hx : x ∉ select G cell B)
    (hy : y ∉ select G cell B) :
    (cell x ∩ B).card + (cell y ∩ B).card ≤ 1 := by
  have hn (z) (hz : z ∉ select G cell B) :
      (cell z ∩ B).card ≤ 1 ∧ z ∉ minimum G (light cell B) := by
    simp only [select,heavy,mem_union,mem_filter,mem_univ,true_and,not_or] at hz
    exact ⟨by omega,hz.2⟩
  by_contra! h'
  obtain ⟨h₁,h₂⟩ := hn x hx
  obtain ⟨h₃,h₄⟩ := hn y hy
  have hl : (restricted G (light cell B)).Adj x y :=
    ⟨h,by simp [light]; omega,by simp [light]; omega⟩
  exact (covers G _ hl).elim h₂ h₄


/-- Every part of the selected cover is paid by twice as many
distinct inputs from its own cells and their neighbours. -/
theorem supply {b : V → Bool} (hb : ∀ x y, G.Adj x y → b x ≠ b y)
    (hd : ∀ x y, x ≠ y → Disjoint (cell x) (cell y)) {T R : Finset V}
    (ht : T ⊆ select G cell B) (hr : T ⊆ R)
    (ha : ∀ x ∈ T, ∀ y, G.Adj x y → y ∈ R) :
    2 * T.card ≤ (R.biUnion cell ∩ B).card := by
  let U := T ∩ heavy cell B
  let S := T \ heavy cell B
  let L := light cell B
  let N := outside G L S
  let f (x : V) := (cell x ∩ B).card
  have hs : S ⊆ minimum G L := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (ht hx)).resolve_left hx'
  have hn := outside_card G hs hb
  have he : N ⊆ R := by
    intro y hy
    obtain ⟨_,_,x,hx,h⟩ := (outside_mem G).mp hy
    exact ha x (mem_sdiff.mp hx).1 y h
  have hsn : Disjoint S N := disjoint_left.mpr fun _ h h' =>
    ((outside_mem G).mp h').2.1 (hs h)
  have hl : S ∪ N ⊆ L := union_subset (hs.trans (minimum_subset G L))
    (fun _ hx => ((outside_mem G).mp hx).1)
  have hf (x) (hx : x ∈ S ∪ N) : f x = 1 := (mem_filter.mp (hl hx)).2
  have hg (x) (hx : x ∈ U) : 2 ≤ f x := (mem_filter.mp (mem_inter.mp hx).2).2
  have hu : Disjoint U (S ∪ N) := disjoint_left.mpr fun x hx hx' =>
    (by have := hg x hx; have := hf x hx'; omega)
  have hsub : U ∪ (S ∪ N) ⊆ R := union_subset (inter_subset_left.trans hr)
    (union_subset (sdiff_subset.trans hr) he)
  have ha' : 2 * U.card ≤ ∑ x ∈ U, f x := by
    simpa [Nat.mul_comm] using sum_le_sum hg
  have hb' : (∑ x ∈ S ∪ N, f x) = S.card + N.card := by
    rw [sum_congr rfl hf, sum_const,card_union_of_disjoint hsn]
    simp
  have hc : S.card + U.card = T.card := card_sdiff_add_card_inter _ _
  have hx : Set.PairwiseDisjoint (↑R : Set V) (fun x => cell x ∩ B) :=
    fun x _ y _ h => (hd x y h).mono inter_subset_left inter_subset_left
  calc
    _ ≤ ∑ x ∈ U ∪ (S ∪ N), f x := by
      rw [sum_union hu,hb']
      change S.card ≤ N.card at hn
      omega
    _ ≤ ∑ x ∈ R, f x := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ = (R.biUnion (fun x => cell x ∩ B)).card := (card_biUnion hx).symm
    _ ≤ _ := by
      refine card_le_card fun i hi => ?_
      obtain ⟨x,hx,h⟩ := mem_biUnion.mp hi
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨x,hx,(mem_inter.mp h).1⟩,(mem_inter.mp h).2⟩

end Mettapedia.Combinatorics.VertexCoverSelection
