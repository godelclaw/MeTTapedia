import Mettapedia.Combinatorics.WitnessRigidity.CubicTestPairs

/-!
# A surviving triple through every index forces a common plane
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubicTest
open Finset
open scoped Classical

variable {I : Type*} {a b c d : Probe I} {s t u : Finset I}
variable {w f g : I → ℚ} {L : List (Probe I)} {i j k : I}

theorem overlap (left : t ⊆ s) (right : u ⊆ s) (large : s.card < t.card + u.card) :
    ∃ i ∈ t, i ∈ u := by
  have cmp := card_le_card (union_subset left right)
  have both := card_union_add_card_inter t u
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (t ∩ u).card)
  exact ⟨i,mem_inter.mp hi⟩

theorem two_among_four (a : Probe I) (low : 4 ≤ s.card) :
    ∃ t ⊆ s, t.card = 2 ∧ Kill a t := by
  by_contra! h
  have no (i) (hi : i ∈ s) (j) (hj : j ∈ s) (kill : Kill a {i,j}) : i = j := by
    by_contra ne
    exact h _ (insert_subset hi (singleton_subset_iff.mpr hj))
      (card_eq_two.mpr ⟨i,j,ne,rfl⟩) kill
  have flat : Flat a s := by
    intro i hi j hj
    by_contra ne
    exact ne (congrArg a.tag (no i hi j hj (Kill.cross ne)))
  have inj : Set.InjOn a.height s := fun i hi j hj same =>
    no i hi j hj ⟨_,a.shift (a.height j),by simp [same]⟩
  have cap := a.cap s flat
  rw [card_image_of_injOn inj] at cap
  omega

theorem survivor (p : Costs s [a,b,c]) (five : s.card = 5) (m : i ∈ s) :
    ∃ t ⊆ s, i ∈ t ∧ t.card = 3 ∧ Costs t [a,b] := by
  obtain ⟨t,sub,size,kill⟩ := two_among_four (s := s.erase i) c (by
    rw [card_erase_of_mem m,five])
  have inc := sub.trans (erase_subset _ _)
  exact ⟨s \ t,sdiff_subset,mem_sdiff.mpr ⟨m,fun h => notMem_erase i s (sub h)⟩,
    by rw [card_sdiff_of_subset inc,size,five],p.left.swap.drop kill⟩

theorem plane (p : Costs s [a,b,c]) (five : s.card = 5) : Flat a s := by
  intro i hi j hj
  obtain ⟨t,st,mt,ct,pt⟩ := survivor p five hi
  obtain ⟨u,su,mu,cu,pu⟩ := survivor p five hj
  obtain ⟨k,kt,ku⟩ := overlap st su (by omega)
  exact ((pair pt ct.le).1 i mt k kt).trans ((pair pu cu.le).1 k ku j mu)

theorem spectrum (p : Costs s [a,b,c]) (five : s.card = 5) :
    (s.image a.height).card = 3 := by
  obtain ⟨i,hi⟩ := p.nonempty
  obtain ⟨t,st,_,ct,pt⟩ := survivor p five hi
  have sub := card_le_card (image_mono (f := a.height) st)
  rw [card_image_of_injOn (pair pt ct.le).2,ct] at sub
  exact le_antisymm (a.cap s (plane p five)) sub

end Mettapedia.Combinatorics.WitnessRigidity.CubicTest
