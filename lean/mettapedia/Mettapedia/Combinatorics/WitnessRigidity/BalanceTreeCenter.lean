import Mettapedia.Combinatorics.WitnessRigidity.BalanceTreeCut

/-!
# An unmarked vertex and its incident cuts cover a whole class
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
open Finset JointTest FairCube
open scoped Classical

variable {I : Type*}

noncomputable section

variable {A J D : Type*} [Fintype A] [Fintype J] [Fintype D]
variable {p q : J → A} {c : A → D} {e : J} {s : Finset A} {x : A} {n : ℕ}
variable {S : J → Finset A}

def incident (p q : J → A) (x : A) := univ.filter (fun j => p j = x ∨ q j = x)

omit [Fintype D] in
theorem center (h : ∀ j, Cut p q c j (S j))
    (hcard : Fintype.card J < Fintype.card A) :
    ∃ x, ∀ e ∈ incident p q x, x ∉ S e := by
  let mark (e : J) := if p e ∈ S e then p e else q e
  have hn : ¬ Function.Surjective mark :=
    fun hu => hcard.not_ge (Fintype.card_le_of_surjective mark hu)
  obtain ⟨x,hx⟩ := not_forall.mp hn
  refine ⟨x,?_⟩
  intro e he hm
  rcases (mem_filter.mp he).2 with hp|hq
  · exact hx ⟨e,by simp [mark,hp,hm]⟩
  have hh : p e ∉ S e := fun hp => (h e).separates
    (iff_of_true hp (by rwa [hq]))
  exact hx ⟨e,by simp [mark,hh,hq]⟩

omit [Fintype D] in
theorem cover (h : ∀ j, Cut p q c j (S j)) (hc : Connects p q c)
    (hx : ∀ e ∈ incident p q x, x ∉ S e) :
    cell c x ⊆ insert x ((incident p q x).biUnion S) := by
  let B := insert x ((incident p q x).biUnion S)
  have he (j : J) : p j ∈ B ↔ q j ∈ B := by
    by_cases hj : j ∈ incident p q x
    · have ha := hx j hj
      have hh := (h j).separates
      rcases (mem_filter.mp hj).2 with hj'|hj'
      · have hu : q j ∈ S j := by by_contra hn; exact hh (iff_of_false (hj' ▸ ha) hn)
        exact iff_of_true (mem_insert.mpr (.inl hj')) (mem_insert_of_mem
          (mem_biUnion.mpr ⟨j,hj,hu⟩))
      · have hu : p j ∈ S j := by by_contra hn; exact hh (iff_of_false hn (hj' ▸ ha))
        exact iff_of_true (mem_insert_of_mem (mem_biUnion.mpr ⟨j,hj,hu⟩))
          (mem_insert.mpr (.inl hj'))
    have ha : p j ≠ x := fun he => hj (mem_filter.mpr ⟨mem_univ _,.inl he⟩)
    have hb : q j ≠ x := fun he => hj (mem_filter.mpr ⟨mem_univ _,.inr he⟩)
    simp only [B,mem_insert,ha,hb,false_or,mem_biUnion]
    exact exists_congr fun e => and_congr_right fun hmem =>
      (h e).agrees j (fun he => hj (he.symm ▸ hmem))
  intro y hy
  have hh := hc (bit (· ∈ B)) (fun j => by simp [bit,he j]) y x (mem_filter.mp hy).2
  by_contra hn
  have hb : x ∈ B := mem_insert_self _ _
  have hn' : y ∉ B := hn
  simp [bit,hb,hn'] at hh

end

end Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
