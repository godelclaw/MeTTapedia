import MettapediaFourColor.LocalPortDestinations

/-!
# Two spare incidences

On a rim with no fees, each five touches a non-five. If two
non-fives touch, each uses one of the two spare incidences. No
five then touches two non-fives. The fives pair off. Otherwise
each non-five is a six between unpaid fives.
-/
namespace FourColor.Augment.Local.Port.Wheel.Tile
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {n : ℕ} {p t w : Index n → ℕ} (b : Tiling p t w)
  (free : ∀ i, w i = 0) (long : 3 * (∑ i, c p i) ≤ n + 7)
include b free long

theorem spare :
    (∑ i, excess p t i) ≤ 2 ∧ ∀ i, t i = 0 := by
  have none (i) : t i = 0 := by
    have := b.pays i
    rw [free] at this
    omega
  have h : (∑ i, (excess p t i + 1)) = ∑ i, mult p t i :=
    Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (b.all i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
    length_sum,none,show Fintype.card (Index n) = n+5 from Fintype.card_fin _]
    at h
  exact ⟨by omega,none⟩

theorem low_spare (i : Index n) (h : p i ≠ 5) : p i = 6 := by
  by_contra ne
  have big : 7 ≤ p i := by have := b.low i; omega
  have l : p (i-1) ≠ 5 := by
    intro f
    have a := b.high _ f (.inr (by rwa [sub_add_cancel]))
    rw [free] at a
    omega
  have r : p (i+1) ≠ 5 := by
    intro f
    have a := b.high _ f (.inl (by rwa [add_sub_cancel_right]))
    rw [free] at a
    omega
  have total := (spare b free long).1
  have sub : (∑ k ∈ ({i,i+1} : Finset _), excess p t k) ≤ 2 :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans total
  rw [Finset.sum_pair (step i)] at sub
  simp only [excess,mult,c,h,l,r,add_sub_cancel_right,↓reduceIte] at sub
  omega

theorem fork :
    (∀ i, gate p w i = c p i) ∨
    ((pairs p t).Nonempty ∧ ∀ i, p i =
      if i ∈ pairs p t ∨ i-1 ∈ pairs p t then 5 else 6) := by
  obtain ⟨total,none⟩ := spare b free long
  by_cases touch : ∃ i, p i ≠ 5 ∧ p (i+1) ≠ 5
  · right
    obtain ⟨j,l,r⟩ := touch
    have profile (i) : p i = if i ∈ pairs p t ∨ i-1 ∈ pairs p t then 5 else 6 := by
      simp only [mem,sub_add_cancel,none,and_true]
      by_cases f : p i = 5
      · have a : i ≠ j := by rintro rfl; exact l f
        have z : i ≠ j+1 := by rintro rfl; exact r f
        have sub : (∑ k ∈ ({i,j,j+1} : Finset _), excess p t k) ≤ 2 :=
          (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans total
        rw [Finset.sum_insert (by simp [a,z]),Finset.sum_pair (step j)] at sub
        have bound : mult p t i ≤ 1 := by
          simp only [excess,mult,c,l,r,add_sub_cancel_right,↓reduceIte] at sub
          unfold mult c
          omega
        have pair : p (i+1) = 5 ∨ p (i-1) = 5 := by
          by_contra! h
          simp [mult,c,f,h.1,h.2,none] at bound
        rw [ite_eq_left (pair.imp (fun g => ⟨f,g⟩) (fun g => ⟨g,f⟩))]
        exact f
      simp [low_spare b free long i f]
    refine ⟨?_,profile⟩
    by_contra empty
    have eq := Finset.not_nonempty_iff_eq_empty.mp empty
    have all (i) : c p i = 1 := by
      have h := profile i
      simp [eq] at h
      simp [c,h]
    have count : (∑ i, c p i) = n+5 := by simp [all,Index]
    omega
  left
  intro i
  by_cases h : p i = 5
  · simp [gate,c,h]
  have l : p (i-1) = 5 := by
    by_contra a
    exact touch ⟨i-1,a,by rwa [sub_add_cancel]⟩
  have r : p (i+1) = 5 := by
    by_contra a
    exact touch ⟨i,h,a⟩
  simp [gate,c,low_spare b free long i h,unpaid,l,r,free]

end
end FourColor.Augment.Local.Port.Wheel.Tile
