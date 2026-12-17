import MettapediaFourColor.LocalCore

/-!
# Joining exposure requests of opposite signs

An edge of the loose graph always changes sign. For two requests
coming from different sides we can combine the two neighbourhood
budgets. The statement concerns one actual maximum matching.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] {G : SimpleGraph V} {p : V → F2}
  {X Y D : Finset V} {x y : V}

theorem Together.join (a : Together G p X) (b : Together G p Y)
    (sep : ∀ i ∈ X, ∀ j ∈ Y, p i ≠ p j) : Together G p (X ∪ Y) := by
  obtain ⟨D,c⟩ := core_exists (good a.choose_spec.1)
  obtain ⟨ix,rx⟩ := c.must a
  obtain ⟨iy,ry⟩ := c.must b
  apply c.sufficient (Finset.union_subset ix iy)
  intro S s
  let P (i : V) := ∃ j ∈ X, p i = p j
  let A := D.filter (fun i => i ∈ S ∨ ¬P i)
  let B := D.filter (fun i => i ∈ S ∨ P i)
  have ss : S ⊆ D := s.trans Finset.sdiff_subset
  have ka : A ⊆ D \ X := by
    intro i h
    obtain ⟨d,r⟩ := Finset.mem_filter.mp h
    exact Finset.mem_sdiff.mpr ⟨d,fun u => r.elim
      (fun t => (Finset.mem_sdiff.mp (s t)).2 (Finset.mem_union.mpr (.inl u)))
      (fun n => n ⟨i,u,rfl⟩)⟩
  have kb : B ⊆ D \ Y := by
    intro i h
    obtain ⟨d,r⟩ := Finset.mem_filter.mp h
    refine Finset.mem_sdiff.mpr ⟨d,fun u => ?_⟩
    rcases r with t|⟨j,f,k⟩
    · exact (Finset.mem_sdiff.mp (s t)).2 (Finset.mem_union.mpr (.inr u))
    exact sep j f i u k.symm
  have u : A ∪ B = D := by
    ext i
    simp only [A,B,Finset.mem_union,Finset.mem_filter]
    tauto
  have v : S ⊆ A ∩ B := fun _ h => Finset.mem_inter.mpr
    ⟨Finset.mem_filter.mpr ⟨ss h,.inl h⟩,Finset.mem_filter.mpr ⟨ss h,.inl h⟩⟩
  have k : neighbours G p A ∩ neighbours G p B ⊆ neighbours G p S := by
    intro i hi
    obtain ⟨h,l⟩ := Finset.mem_inter.mp hi
    obtain ⟨d,j,f,e⟩ := Finset.mem_filter.mp h
    obtain ⟨_,m,z,t⟩ := Finset.mem_filter.mp l
    obtain ⟨dj,r⟩ := Finset.mem_filter.mp f
    obtain ⟨dm,w⟩ := Finset.mem_filter.mp z
    refine Finset.mem_filter.mpr ⟨d,?_⟩
    rcases r with r|r
    · exact ⟨j,r,e⟩
    rcases w with w|⟨n,o,q⟩
    · exact ⟨m,w,t⟩
    have same := (show ∀ x y z : F2, x ≠ z → y ≠ z → x = y by decide +kernel)
      (p j) (p m) (p i) (fun u => avail.mp (c.inside dj) i ⟨e,u⟩)
        (fun u => avail.mp (c.inside dm) i ⟨t,u⟩)
    exact (r ⟨n,o,same.trans q⟩).elim
  have l := Finset.card_union_add_card_inter A B
  rw [u] at l
  have w := Finset.card_union_add_card_inter (neighbours G p A) (neighbours G p B)
  have r := Finset.card_le_card (Finset.union_subset
    (nsub (G := G) (p := p) (ka.trans Finset.sdiff_subset))
    (nsub (kb.trans Finset.sdiff_subset)))
  have o := Finset.card_le_card k
  have t := Finset.card_le_card v
  have z := c.tight
  have m := rx A ka
  have n := ry B kb
  have e := Finset.card_union_le X Y
  omega

theorem Core.across (c : Core G p D) (hx : x ∈ D) (hy : y ∈ D) (sep : p x ≠ p y) :
    Together G p {x,y} := by
  have a := (c.single x).mpr hx
  have b := (c.single y).mpr hy
  rw [← Finset.singleton_union]
  exact a.join b (by simpa using sep)

end
end FourColor.Augment.Local
