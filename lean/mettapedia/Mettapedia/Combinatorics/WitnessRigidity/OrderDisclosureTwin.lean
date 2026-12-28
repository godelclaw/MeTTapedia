import Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosureRanks

/-!
# Two orders agree precisely up to exchange of the first pair
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
open Finset DecisionObserver ObserverDensity
open scoped Classical

variable {I : Type*} [Fintype I]

noncomputable section

variable {n : ℕ} {p q : Equiv.Perm (Fin (n+2))}

def flip (p : Equiv.Perm (Fin (n+2))) :=
  p.trans (Equiv.swap (0 : Fin (n+2)) 1)

theorem flip_zero (p : Equiv.Perm (Fin (n+2))) : (flip p).symm 0 = p.symm 1 := by
  simp [flip]

theorem flip_ne (p : Equiv.Perm (Fin (n+2))) : flip p ≠ p := by
  intro he
  have hh := flip_zero p
  rw [he] at hh
  exact zero_ne_one (p.symm.injective hh)

theorem flip_first (p : Equiv.Perm (Fin (n+2))) {i : Fin (n+2)} (hi : 0 < i.val) :
    first (flip p) i = first p i := by
  ext x
  rw [mem_first,mem_first]
  change Equiv.swap (0 : Fin (n+2)) 1 (p x) ≤ i ↔ p x ≤ i
  have hl : (1 : Fin (n+2)) ≤ i := by rw [Fin.le_def]; simp; exact hi
  by_cases hz : p x = 0
  · simp [hz,hl]
  by_cases hu : p x = 1
  · simp [hu,hl]
  rw [Equiv.swap_apply_of_ne_of_ne hz hu]

theorem twin (p : Equiv.Perm (Fin (n+2))) :
    shapes (ranked (flip p)) = shapes (ranked p) := by
  ext s
  rw [ranked_shapes,ranked_shapes]
  exact exists_congr fun i => and_congr_right fun hi => by rw [flip_first p hi]

theorem compare (he : shapes (ranked p) = shapes (ranked q))
    (hz : p.symm 0 = q.symm 0) (x : Fin (n+2)) : p x ≤ q x := by
  by_cases hx : q x = 0
  · have hh : x = p.symm 0 := by rw [hz,← hx,Equiv.symm_apply_apply]
    rw [hx,hh,Equiv.apply_symm_apply]
  have hi : 0 < (q x).val := Nat.pos_of_ne_zero (fun he' => hx (Fin.ext he'))
  rw [← mem_first,same_first he hi,mem_first]

theorem determine (he : shapes (ranked p) = shapes (ranked q))
    (hz : p.symm 0 = q.symm 0) : p = q :=
  Equiv.ext fun x => le_antisymm (compare he hz x) (compare he.symm hz.symm x)

theorem pair_iff : shapes (ranked p) = shapes (ranked q) ↔ q = p ∨ q = flip p := by
  constructor
  · intro he
    have hh : q.symm 0 ∈ first p 1 := by
      rw [same_first he (by simp : 0 < (1 : Fin (n+2)).val),mem_first]
      simp
    rw [mem_first] at hh
    rcases (show p (q.symm 0) = 0 ∨ p (q.symm 0) = 1 by
      have h₀ : (0 : Fin (n+2)).val = 0 := rfl
      have h₁ : (1 : Fin (n+2)).val = 1 := by simp
      omega) with hz|ho
    · exact Or.inl (determine he.symm (by apply p.injective; rw [hz,Equiv.apply_symm_apply]))
    exact Or.inr (determine (he.symm.trans (twin p).symm)
      (by rw [flip_zero,← ho,Equiv.symm_apply_apply]))
  rintro (rfl|rfl)
  · rfl
  exact (twin _).symm

end

end Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
