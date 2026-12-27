import Mettapedia.Combinatorics.WitnessRigidity.DisjointCosetsUnion

/-!
# The uncovered part of a column inside a rectangle

Remove every strict subrectangle in this column. The remainder is
congruent to the original row indicator modulo the subspace generated
by all strict subrectangle indicators.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DisjointCosets
open Finset Matrix MvPolynomial PrimitiveRows WideMinors TightWeights ReachableRows
open scoped Classical

variable {r : ℕ} {σ K H I J : Type*}

open LaminarMinors

variable [Fintype σ] {U : σ → Set (I × J)}
  {L : σ → Set I} {R : σ → Set J} {e : σ}

noncomputable def children (U : σ → Set (I × J)) (R : σ → Set J) (e : σ) (j : J) :=
  univ.filter (fun k => U k ⊂ U e ∧ j ∈ R k)

noncomputable def rest (U : σ → Set (I × J)) (L : σ → Set I) (R : σ → Set J) (e : σ) (j : J) :=
  L e \ covered L (children U R e j)

theorem child_iff {k : σ} {j : J} :
    k ∈ children U R e j ↔ U k ⊂ U e ∧ j ∈ R k := by
  simp [children]

omit [Fintype σ] in
theorem rows_of_subset (rect : ∀ k, U k = L k ×ˢ R k)
    {k : σ} {j : J} (sub : U k ⊆ U e) (hit : j ∈ R k) : L k ⊆ L e := by
  rw [rect,rect] at sub
  exact fun i h => (sub (a := (i,j)) ⟨h,hit⟩).1

theorem remainder [Finite I] [Field K] {V : Submodule K (I → K)}
    (rect : ∀ k, U k = L k ×ˢ R k) (lam : Laminar U)
    (below : ∀ k, U k ⊂ U e → (U k).Nonempty → flag K (L k) ∈ V) (j : J) :
    flag K (L e) - flag K (rest U L R e j) ∈ V := by
  have sub : covered L (children U R e j) ⊆ L e := by
    rintro i ⟨k,hk,hi⟩
    obtain ⟨lt,hj⟩ := child_iff.mp hk
    exact rows_of_subset rect lt.1 hj hi
  rw [rest,diff_flag K sub]
  apply union_mem
  · intro k hk l hl
    have jk := (child_iff.mp hk).2
    have jl := (child_iff.mp hl).2
    rcases lam k l with dis | le | le
    · rw [rect,rect] at dis
      exact .inl (Set.disjoint_left.mpr fun i x y =>
        Set.disjoint_left.mp dis (show (i,j) ∈ L k ×ˢ R k from ⟨x,jk⟩) ⟨y,jl⟩)
    · exact .inr (.inl (rows_of_subset rect le jk))
    · exact .inr (.inr (rows_of_subset rect le jl))
  intro k hk
  obtain ⟨lt,hj⟩ := child_iff.mp hk
  by_cases ne : (L k).Nonempty
  · obtain ⟨i,hi⟩ := ne
    exact below k lt ⟨(i,j),by rw [rect]; exact ⟨hi,hj⟩⟩
  have eq : flag K (L k) = 0 := by
    funext i
    simp [flag,Set.not_nonempty_iff_eq_empty.mp ne]
  rw [eq]; exact V.zero_mem

theorem survivors (rect : ∀ k, U k = L k ×ˢ R k) (lam : Laminar U)
    {i : I} {j : J} (hj : j ∈ R e) (hi : i ∈ rest U L R e j) (k : σ) :
    (i,j) ∈ U k ↔ U e ⊆ U k := by
  have he : (i,j) ∈ U e := by rw [rect]; exact ⟨hi.1,hj⟩
  refine ⟨fun hk => ?_,fun le => le he⟩
  rcases lam e k with dis | le | le
  · exact (Set.disjoint_left.mp dis he hk).elim
  · exact le
  by_contra no
  rw [rect] at hk
  exact hi.2 ⟨k,child_iff.mpr ⟨⟨le,no⟩,hk.2⟩,hk.1⟩

theorem same_path (rect : ∀ k, U k = L k ×ˢ R k) (lam : Laminar U)
    {i : I} {j l : J} (hj : j ∈ R e) (hl : l ∈ R e)
    (a : i ∈ rest U L R e j) (b : i ∈ rest U L R e l) :
    through U (i,j) = through U (i,l) := by
  ext k
  rw [through_iff,through_iff,survivors rect lam hj a,survivors rect lam hl b]

theorem minimal [Finite I] [Finite J] [Field K] {V : Submodule K (I → K)}
    (existsBad : ∃ k, U k ≠ ∅ ∧ flag K (L k) ∉ V) :
    ∃ e, (U e).Nonempty ∧ flag K (L e) ∉ V ∧
      ∀ k, U k ⊂ U e → (U k).Nonempty → flag K (L k) ∈ V := by
  let s := univ.filter (fun k => (U k).Nonempty ∧ flag K (L k) ∉ V)
  obtain ⟨k,hk,out⟩ := existsBad
  have sn : s.Nonempty := ⟨k,mem_filter.mpr
    ⟨mem_univ _,Set.nonempty_iff_ne_empty.mpr hk,out⟩⟩
  obtain ⟨j,hj,best⟩ := exists_min_image s (fun i => (U i).ncard) sn
  obtain ⟨ne,no⟩ := (mem_filter.mp hj).2
  refine ⟨j,ne,no,fun i lt hi => ?_⟩
  by_contra bad
  exact (best i (mem_filter.mpr ⟨mem_univ _,hi,bad⟩)).not_gt (Set.ncard_lt_ncard lt)

end Mettapedia.Combinatorics.WitnessRigidity.DisjointCosets
