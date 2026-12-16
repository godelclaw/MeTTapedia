import Mettapedia.Combinatorics.WitnessRigidity.HiddenCopies

/-!
# Which top coefficients expose the hidden copies?

Each informative query must replace the visible coordinate by one
of its hidden copies. It simultaneously tests just one ordered pair
of a visible position and an outside position.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y B C S x y : Finset ι}
  {a i j : ι} {k : ℕ}

namespace Hidden

/-- S indexes the monomial on its complement. Queries outside the
degree-d layer always receive zero. -/
def leading (Y : Finset ι) (f : Finset ι → F) (S : Finset ι) : F :=
  if S.card = Y.card then coefficient f Sᶜ else 0

def exchange (Y : Finset ι) (a i : ι) := insert i (Y.erase a)

omit [Fintype ι] in
theorem exchange_inj (ha : a ∈ Y) {b : ι} (hi : i ∉ Y)
    (he : exchange Y a i = exchange Y b j) : a = b ∧ i = j := by
  have hij : i = j := by
    have h : i ∈ exchange Y b j := he ▸ mem_insert_self ..
    exact (mem_insert.mp h).resolve_right (fun h => hi (mem_erase.mp h).2)
  refine ⟨?_,hij⟩
  by_contra hn
  have h : a ∈ exchange Y b j := mem_insert_of_mem (mem_erase.mpr ⟨hn,ha⟩)
  rw [← he] at h
  exact hi (((mem_insert.mp h).resolve_right (notMem_erase a Y)) ▸ ha)

omit [Fintype ι] in
theorem table_ne_base (ha : a ∈ Y) (hne : B.Nonempty) :
    base Y ≠ table Y a B := by
  intro he
  have h₀ : base Y {a} ≠ 0 := by simp [base,ha]
  rw [he,table_ne,ite_eq_left (mem_singleton_self _),
    sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr ha)] at h₀
  exact hne.ne_empty h₀.symm

theorem leading_deviation (ha : a ∈ Y) (hb : Disjoint B Y) (he : Even B.card)
    (hn : leading Y (base Y) S ≠ leading Y (table Y a B) S) :
    ∃ i ∈ B, S = exchange Y a i := by
  have hs : S.card = Y.card := by
    by_contra h
    exact hn (by simp [leading,h])
  rw [leading,leading,ite_eq_left hs,ite_eq_left hs,base_eq Y a,
    coefficient_eq,coefficient_eq,face_eq ha hb he,
    face_eq ha (by simp : Disjoint ∅ Y) (by simp)] at hn
  have hn' : ¬ Disjoint B S := by
    intro hd
    exact hn (by simp [forced,hd])
  have hy : Y ⊆ insert a S := by
    by_contra hh
    have h : ¬ Y ⊆ S := fun h => hh (h.trans (subset_insert ..))
    exact hn (by simp [forced,h,hh,hn'])
  obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp hn'
  refine ⟨i,hi,?_⟩
  have he' : Y.erase a ⊆ S := by
    intro b hb'
    obtain ⟨hne,hb'⟩ := mem_erase.mp hb'
    exact (mem_insert.mp (hy hb')).resolve_left hne
  have hc : (Y.erase a).card + 1 = S.card := (card_erase_add_one ha).trans hs.symm
  symm
  apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hi',he'⟩)
  have ho : i ∉ Y.erase a := notMem_mono (erase_subset ..) (disjoint_left.mp hb hi)
  rw [card_insert_of_notMem ho,hc]

def tested (Y : Finset ι) (T : Finset (Finset ι)) (a : ι) :=
  Yᶜ.filter fun i => exchange Y a i ∈ T

theorem tested_bound (Y : Finset ι) (T : Finset (Finset ι)) :
    ∑ a ∈ Y, (tested Y T a).card ≤ T.card := by
  let U := (Y ×ˢ Yᶜ).filter fun z => exchange Y z.1 z.2 ∈ T
  have he : U.card = ∑ a ∈ Y, (tested Y T a).card := by
    unfold U tested
    simp_rw [card_filter]
    rw [sum_product]
  rw [← he]
  apply card_le_card_of_injOn fun z => exchange Y z.1 z.2
  · exact fun _ h => (mem_filter.mp h).2
  · intro x hx y _ h
    obtain ⟨ha,hi⟩ := mem_product.mp (mem_filter.mp hx).1
    exact Prod.ext_iff.mpr (exchange_inj ha (mem_compl.mp hi) h)

/-- On the all-pinned reference input at most one outside position
per pivot bit can go untested. Otherwise two untested positions can
duplicate that bit without affecting the transcript. -/
theorem test_all_but_one {T : Finset (Finset ι)} (ha : a ∈ Y)
    (separates : ∀ g, Minimum Y g → (∀ S ∈ T, leading Y (base Y) S = leading Y g S) →
      base Y = g) : Yᶜ.card - 1 ≤ (tested Y T a).card := by
  have h : (Yᶜ \ tested Y T a).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro i j hi hj
    by_contra hn
    obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    have hb : Disjoint ({i,j} : Finset ι) Y := by
      simp [disjoint_insert_left,mem_compl.mp hi,mem_compl.mp hj]
    have he : Even ({i,j} : Finset ι).card := by rw [card_pair hn]; decide
    apply table_ne_base ha (insert_nonempty i {j})
    apply separates _ (minimum ha hb he)
    intro S hs
    by_contra h₀
    obtain ⟨u,hu,rfl⟩ := leading_deviation ha hb he h₀
    rcases mem_insert.mp hu with rfl|hu
    · exact hi' (mem_filter.mpr ⟨hi,hs⟩)
    · rw [mem_singleton] at hu
      subst u
      exact hj' (mem_filter.mpr ⟨hj,hs⟩)
  rw [card_sdiff_of_subset (show tested Y T a ⊆ Yᶜ from filter_subset ..)] at h
  omega

/-- A lower bound even with a common witness, a top monomial of known
value and an exact minimum weight promise. The output is the function
itself, allowing arbitrary representations through a decoding map. -/
theorem leading_lower_bound {A : Type*} (Y : Finset ι)
    (t : QueryTree (Finset ι) F A k) (decode : A → Finset ι → F)
    (correct : ∀ g, Minimum Y g → decode (t.run (leading Y g)) = g) :
    Y.card * (Yᶜ.card - 1) ≤ k := by
  let T := t.trace (leading Y (base Y))
  have hs : ∀ g, Minimum Y g → (∀ S ∈ T, leading Y (base Y) S = leading Y g S) →
      base Y = g := by
    intro g hg he
    exact (correct _ (minimum_base Y)).symm.trans
      ((congrArg decode (t.indistinguishable he)).trans (correct g hg))
  have h := sum_le_sum (s := Y) (fun _ ha => test_all_but_one ha hs)
  rw [sum_const,nsmul_eq_mul] at h
  exact h.trans ((tested_bound Y T).trans (t.trace_bound _))

end Hidden

end Mettapedia.Combinatorics.WitnessRigidity
