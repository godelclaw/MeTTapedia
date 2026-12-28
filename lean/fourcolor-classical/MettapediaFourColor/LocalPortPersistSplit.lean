import MettapediaFourColor.LocalPortPersistLift

/-!
# Split the last round by the colour missing from the rim
-/
namespace FourColor.Augment.Local.Port.Dual.Persist
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Moment.Chamber.Layer.Batch
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {W : Type} {G : SimpleGraph W} {p q r : W → Ink} {d m : Ink} {x y : W} {N : Finset W}

def samePair (d m z : Ink) := z = m ∨ z + d = m

def first (p q : W → Ink) (d m : Ink) (i : W) :=
  if samePair d m (p i) then q i else p i

theorem stays {u v : Ink} (step : u = v ∨ u + d = v) :
    samePair d m u ↔ samePair d m v := by
  unfold samePair
  exact (show ∀ x y d m : Ink, (x = y ∨ x+d = y) →
    (x = m ∨ x+d = m ↔ y = m ∨ y+d = m) by decide +kernel) _ _ _ _ step

theorem partial_round (step : Round G p q d) (m : Ink) :
    Round G p (first p q d m) d := by
  have self (i) : p i = first p q d m i ∨ p i + d = first p q d m i := by
    unfold first
    split
    · exact step.step i
    · exact .inl rfl
  refine ⟨step.nz,step.start,?_,self⟩
  intro i j e eq
  have same := (stays (m := m) (self i)).trans ((eq.symm ▸
    (stays (m := m) (self j)).symm :
    samePair d m (first p q d m i) ↔ samePair d m (p j)))
  by_cases a : samePair d m (p i)
  · exact step.last e (by simpa only [first,ite_eq_left a,ite_eq_left (same.mp a)] using eq)
  exact step.start e (by simpa only [first,ite_eq_right a,ite_eq_right (mt same.mpr a)] using eq)

theorem clean (step : Round G p q d) (s : Alone N p y) (off : ¬samePair d m (p y)) :
    Alone N (first p q d m) y := by
  intro i e ne eq
  simp only [first,ite_eq_right off] at eq
  by_cases z : samePair d m (p i)
  · rw [ite_eq_left z] at eq
    exact off (eq ▸ (stays (step.step i)).mp z)
  exact s i e ne (by simpa [first,z] using eq)

end
end FourColor.Augment.Local.Port.Dual.Persist
