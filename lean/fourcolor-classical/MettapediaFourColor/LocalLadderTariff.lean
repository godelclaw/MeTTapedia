import MettapediaFourColor.LocalLadderRow

/-! What one row of arbitrary width can charge to a cut. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

abbrev Stripe (k : ℕ) := Finset (I k)

def pairs (t : ℕ) (z : Stripe k) := z.filter fun j => east t j ∧ mate t j ∈ z
def solo (t : ℕ) (z : Stripe k) := z.filter fun j => mate t j ∉ z
def changes (w z : Stripe k) := (w \ z) ∪ (z \ w)

theorem changes_card (w z : Stripe k) :
    (changes w z).card = (w \ z).card + (z \ w).card :=
  Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ x y =>
    (Finset.mem_sdiff.mp x).2 (Finset.mem_sdiff.mp y).1)

theorem rung_count (t : ℕ) (z : Stripe k) :
    z.card = 2 * (pairs t z).card + (solo t z).card := by
  let f := z.filter fun j => mate t j ∈ z
  have x : z.card = f.card + (solo t z).card :=
    (Finset.card_filter_add_card_filter_not (s := z) (fun j => mate t j ∈ z)).symm
  have a : (f.filter fun j => east t j) = pairs t z := by
    ext; simp [f,pairs]; tauto
  have b : (f.filter fun j => ¬east t j) = (pairs t z).image (mate t) := by
    ext j
    simp only [f,pairs,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨m,n⟩,s⟩
      exact ⟨mate t j,⟨n,(east_mate t j).mpr s,by simpa using m⟩,mate_mate _ _⟩
    rintro ⟨i,⟨m,e,n⟩,rfl⟩
    exact ⟨⟨n,by simpa using m⟩,by simp [east_mate,e]⟩
  have d := Finset.card_filter_add_card_filter_not (s := f) (fun j => east t j)
  have i : Function.Injective (mate (k := k) t) := Function.LeftInverse.injective (mate_mate t)
  rw [a,b,Finset.card_image_of_injective _ i] at d
  omega

theorem separated (t : ℕ) (z : Stripe k) (v : z.card = 2) (u : (pairs t z).card = 1) :
    (pairs (t+1) z).card = 0 := by
  have r : solo t z = ∅ := Finset.card_eq_zero.mp (by have := rung_count t z; omega)
  apply Finset.card_eq_zero.mpr
  by_contra q
  obtain ⟨j,s⟩ := Finset.nonempty_iff_ne_empty.mpr q
  obtain ⟨a,_,b⟩ := Finset.mem_filter.mp s
  have p : mate t j ∈ z := by
    by_contra e
    have d : j ∈ solo t z := Finset.mem_filter.mpr ⟨a,e⟩
    rw [r] at d
    contradiction
  have e : ({j,mate t j,mate (t+1) j} : Stripe k) ⊆ z := by
    intro x h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> assumption
  have d := Finset.card_le_card e
  have u := mate_shift t j
  have m := mate_ne t j
  have n := mate_ne (t+1) j
  simp [u.symm,m.symm,n.symm,v] at d

theorem tariff (t : ℕ) (w z : Stripe k) :
    w.card ≤ (changes w z).card + z.card ∧
    w.card ≤ (changes w z).card + (solo t z).card + 2 * (pairs t w).card := by
  have a : w ⊆ changes w z ∪ z := by
    intro i p
    by_cases q : i ∈ z <;> simp [changes,p,q]
  refine ⟨(Finset.card_le_card a).trans (Finset.card_union_le _ _),?_⟩
  have b : solo t w ⊆ ((w \ z) ∪ (z \ w).image (mate t)) ∪ solo t z := by
    intro i h
    obtain ⟨s,r⟩ := Finset.mem_filter.mp h
    by_cases d : i ∈ z
    · by_cases e : mate t i ∈ z
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨_,Finset.mem_sdiff.mpr ⟨e,r⟩,mate_mate t i⟩))
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨d,e⟩)
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨s,d⟩))
  have g : (solo t w).card ≤ ((w \ z).card + (z \ w).card) + (solo t z).card :=
    (Finset.card_le_card b).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add le_rfl Finset.card_image_le)) le_rfl))
  rw [changes_card]
  have := rung_count t w
  omega

end
end FourColor.Augment.Local.Ladder
