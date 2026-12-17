import MettapediaFourColor.LocalColumns

/-!
# A shore bound without enumerating cuts

A black wire uses two rows. With at most five crossing edges these
are the only occupied rows, each with a single forward exit. On an
inner row the forward neighbour of a black wire must be white or
have a wire leaving the shore. Consequently at most two wires can
lie wholly in the shore, and at most one if the cut has size four.
-/
namespace FourColor.Augment.Local.Barrel
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {k : ℕ} {S : Finset (V k)} {C : Finset (Sym2 (V k))}

theorem no_caps (x : V k) (c : cap k (ht x)) : ¬ cap k (ht (mate x)) := by
  have a := wire_step (mate_spec x)
  have b := wire_step (mate_spec x).symm
  unfold cap at *
  omega

theorem two_only {A : Type} [DecidableEq A] (T : Finset A) {x y : A}
    (a : x ∈ T) (b : y ∈ T) (ne : x ≠ y) (l : T.card ≤ 2) : T = {x,y} := by
  symm
  exact Finset.eq_of_subset_of_card_le (Finset.insert_subset a (Finset.singleton_subset_iff.mpr b))
    (by simpa [ne] using l)

theorem Partial.pair (p : Partial S) (b : Boundary S C) (small : C.card ≤ 5)
    (x : V k) (a : x ∈ S) (d : mate x ∈ S) (c : ¬ cap k (ht x)) :
    S.card ≤ 5 ∧ (C.card ≤ 4 → S.card ≤ 2) := by
  have cost := b.cost
  have rows := p.rows
  have f : (exits S forth).card ≤ 2 := by omega
  have e := two_only (S.image ht) (Finset.mem_image_of_mem ht a)
    (Finset.mem_image_of_mem ht d) (mate_diff x) (by omega)
  have ends (i) (z : i ∈ S) : ht i = ht x ∨ ht i = ht (mate x) := by
    simpa [e] using (Finset.mem_image_of_mem ht z : ht i ∈ S.image ht)
  obtain ⟨u,eu,hu⟩ := p.leave a
  obtain ⟨v,ev,hv⟩ := p.leave d
  have ne : u ≠ v := by
    rintro rfl
    exact mate_diff x (hu.symm.trans hv)
  have ee := two_only (exits S forth) eu ev ne f
  have count : (exits S forth).card = 2 := by rw [ee]; simp [ne]
  let T := (exits S mate).image back ∪ {u}
  have mark (i) (z : i ∈ S) (m : mate i ∈ S) (h : ht i = ht x) : i ∈ T := by
    by_cases q : forth i ∈ S
    · have r : ht (mate i) = ht (mate x) :=
        (ends _ m).resolve_left (fun t => mate_diff i (h.trans t.symm))
      have w : mate (forth i) ∉ S := by
        intro j
        rcases ends _ j with t|t
        · exact mate_diff (forth i) (by rw [ht_forth,h,t])
        exact alternating (x := i) (by rwa [h]) (t.trans r.symm)
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨forth i,exit.mpr ⟨q,w⟩,back_forth _⟩)
    have t : i ∈ exits S forth := exit.mpr ⟨z,q⟩
    rw [ee,Finset.mem_insert,Finset.mem_singleton] at t
    rcases t with rfl|rfl
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    exact (mate_diff x (h.symm.trans hv)).elim
  have sub : S ⊆ exits S mate ∪ (T ∪ T.image mate) := by
    intro i z
    by_cases m : mate i ∈ S
    · apply Finset.mem_union_right
      rcases ends i z with t|t
      · exact Finset.mem_union_left _ (mark i z m t)
      have s : ht (mate i) = ht x :=
        (ends _ m).resolve_right (fun l => mate_diff i (t.trans l.symm))
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨mate i,mark _ m (by simpa using z) s,mate_mate i⟩)
    exact Finset.mem_union_left _ (exit.mpr ⟨z,m⟩)
  have l := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have r := Finset.card_union_le T (T.image mate)
  have w : (T.image mate).card ≤ T.card := Finset.card_image_le
  have j : T.card ≤ (exits S mate).card + 1 := by
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le (by simp))
  omega

theorem Partial.bound (p : Partial S) (b : Boundary S C) (small : C.card ≤ 5) :
    S.card ≤ 5 ∧ (C.card ≤ 4 → S.card ≤ 2) := by
  by_cases internal : ∃ x ∈ S, mate x ∈ S
  · obtain ⟨x,a,d⟩ := internal
    by_cases c : cap k (ht x)
    · exact p.pair b small (mate x) d (by simpa using a) (no_caps _ c)
    exact p.pair b small x a d c
  push Not at internal
  have l := Finset.card_le_card (show S ⊆ exits S mate from
    fun i a => exit.mpr ⟨a,internal i a⟩)
  have t := b.cost
  by_cases s : S.Nonempty
  · obtain ⟨x,a⟩ := s
    obtain ⟨u,v,_⟩ := p.leave a
    have := Finset.card_pos.mpr ⟨u,v⟩
    omega
  simp [Finset.not_nonempty_iff_eq_empty.mp s]

end
end FourColor.Augment.Local.Barrel
