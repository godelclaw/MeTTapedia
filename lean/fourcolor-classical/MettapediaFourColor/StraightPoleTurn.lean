import MettapediaFourColor.StraightPoleFanGain

/-!
# An isolated pentagon forces three large faces in a chain
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

omit [G.LocallyFinite] [Finite W] in
/-- Some two consecutive steps both change the label.
Equality and inequality cannot alternate around a pentagon. -/
theorem turn_twice (z : Fin 5 → W) (skip : ∀ i, z i ≠ z (i + 2)) :
    ∃ i, z i ≠ z (i + 1) ∧ z (i + 1) ≠ z (i + 2) := by
  classical
  have lemma5 : ∀ f : Fin 5 → Bool, (∀ i, f i = true ∨ f (i + 1) = true) →
      ∃ i, f i = true ∧ f (i + 1) = true := by decide +kernel
  have step (i : Fin 5) : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl
  let f (i : Fin 5) := decide (z i ≠ z (i + 1))
  have ok (i) : f i = true ∨ f (i + 1) = true := by
    simp only [f,decide_eq_true_eq,step]
    by_cases h : z i = z (i + 1)
    · exact .inr (fun a => skip i (h.trans a))
    exact .inl h
  obtain ⟨i,u,v⟩ := lemma5 f ok
  exact ⟨i,of_decide_eq_true u,by simpa only [f,decide_eq_true_eq,step] using v⟩

include geo in
theorem bare_fork (cov : Covered G) (dp : G.degree p = 5) (bare : ¬Touch G p) :
    ∃ v, Two G p v ∧ Fork G v := by
  obtain ⟨z,t,skip,link⟩ := ring geo cov dp bare
  obtain ⟨i,a,b⟩ := turn_twice z skip
  obtain ⟨u,v,e,f,h⟩ := link i
  obtain ⟨j,k,l,m,n⟩ := link (i + 1)
  rw [show i + 1 + 1 = i + 2 by fin_cases i <;> rfl] at n
  exact ⟨_,t (i + 1),z i,z (i + 2),
    ⟨a.symm,(t i).1,.cons h.symm (.cons f.symm (.cons e.symm .nil)),by simp⟩,
    ⟨b,(t _).1,.cons l (.cons m (.cons n .nil)),by simp⟩,skip i⟩

end
end FourColor.Augment.Local.Straight.Surround
