import MettapediaFourColor.StraightPoleBetween

/-!
# Every free run pays three sites of the pentagon
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

omit [G.LocallyFinite] in
theorem pay_run (F : Fin 5 → Prop) (f : Fin 5 → ℕ)
    (pair : ∀ i, F i → F (i + 1) → F (i + 2) → 2 ≤ f (i + 1) ∧ 2 ≤ f (i + 2))
    (both : ∀ i, ¬F i → ¬F (i + 1) → 2 ≤ f (i + 1))
    (run : ∃ i, F i ∧ F (i + 1) ∧ F (i + 2)) : 6 ≤ ∑ j, f j := by
  obtain ⟨i,l,m,r⟩ := run
  obtain ⟨h₁,h₂⟩ := pair i l m r
  have third : 2 ≤ f (i + 3) ∨ 2 ≤ f (i + 4) ∨ 2 ≤ f i := by
    by_cases next : F (i + 3)
    · have h := pair (i + 1) m (by rwa [show i + 1 + 1 = i + 2 by abel])
        (by rwa [show i + 1 + 2 = i + 3 by abel])
      exact .inl (by rw [show i + 3 = i + 1 + 2 by abel]; exact h.2)
    by_cases last : F (i + 4)
    · have u := (by decide +kernel : ∀ j : Fin 5, j + 4 + 1 = j) i
      have h := pair (i + 4) last (by rwa [u])
        (by rwa [show i + 4 + 2 = i + 4 + 1 + 1 by abel,u])
      exact .inr (.inr (by rw [u] at h; exact h.1))
    have h := both (i + 3) next (by rwa [show i + 3 + 1 = i + 4 by abel])
    exact .inr (.inl (by rwa [show i + 3 + 1 = i + 4 by abel] at h))
  have rot : (∑ j : Fin 5, f (i + j)) = ∑ j, f j := Equiv.sum_comp (Equiv.addLeft i) f
  rw [← rot,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_one,add_zero]
  change 6 ≤ f i + (f (i + 1) + (f (i + 2) + (f (i + 3) + f (i + 4))))
  omega

end
end FourColor.Augment.Local.Straight.Surround
