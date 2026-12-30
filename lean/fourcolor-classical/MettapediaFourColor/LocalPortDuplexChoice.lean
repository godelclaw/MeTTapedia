import MettapediaFourColor.LocalPortDuplexShore

/-!
# The two possible exits at the third turn
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Duplex
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore RimWord Port.Dual.Moment
variable {W : Type} {G H : SimpleGraph W} {x y i j : W} {p q r : W → Ink}
  {a b c d e f t : Ink} {z : Fin 6 → W} {S : Finset (W → Ink)}
  {w : Word 6}

theorem match_bit (a b : Ink) : bit (a+b) b = bit (a+b) a :=
  (show ∀ x y : Ink, bit (x+y) y = bit (x+y) x by decide +kernel) _ _

theorem separate_bit (m : Names a b c d) : bit (a+b) a ≠ bit (a+b) c :=
  (show ∀ x y z : Ink, x ≠ y → x ≠ z → y ≠ z → bit (x+y) x ≠ bit (x+y) z by
    decide +kernel) _ _ _ m.ab m.ac m.bc

theorem right_choice (m : Names a b c d) :
    Turn (sideWord a b c d) (a + b) 3 ∧ ∀ j : Fin 6, j ≠ 3 →
      Turn (sideWord a b c d) (a + b) j →
      shore (sideWord a b c d) (a + b) j = goal a b c d ∨
      shore (sideWord a b c d) (a + b) j = ![a, b, d, c, a, c] := by
  have one := match_bit a b
  have two : bit (a+b) d = bit (a+b) c := by rw [twin m,match_bit]
  have u := separate_bit m
  have k : d + (a+b) = c := by rw [twin m,add_comm c d,finish]
  have l : c + (a+b) = d := by rw [twin m,finish]
  have r : b + (a+b) = a := by rw [add_comm a b,finish]
  refine ⟨show bit (a+b) c ≠ bit (a+b) b from one.symm ▸ u.symm,?_⟩
  intro j ne h
  have cases : j = 1 ∨ j = 4 ∨ j = 5 := by
    fin_cases j
    · exact (h one.symm).elim
    · exact .inl rfl
    · exact (h two).elim
    · exact (ne rfl).elim
    · exact .inr (.inl rfl)
    exact .inr (.inr rfl)
  rcases cases with rfl|rfl|rfl
  · left
    funext j
    fin_cases j <;> simp [shore,colour,Dual.between,sideWord,goal,two,k,l]
  · right
    funext j
    fin_cases j <;> simp [shore,colour,Dual.between,sideWord,r]
  right
  funext j
  fin_cases j <;> simp [shore,colour,Dual.between,sideWord,r,one,u.symm]

theorem left_choice (m : Names a b c d) :
    Turn (cycleWord a b c) (a + d) 3 ∧ ∀ j : Fin 6, j ≠ 3 →
      Turn (cycleWord a b c) (a + d) j →
      shore (cycleWord a b c) (a + d) j = goal a b c d ∨
      shore (cycleWord a b c) (a + d) j = ![a, b, c, a, c, b] := by
  have two : bit (a+d) c = bit (a+d) b := by rw [twin m.adbc,match_bit]
  have u := separate_bit m.adbc
  have k : c + (a+d) = b := by rw [twin m.adbc,add_comm b c,finish]
  have l : b + (a+d) = c := by rw [twin m.adbc,finish]
  refine ⟨u,?_⟩
  intro j ne h
  have cases : j = 0 ∨ j = 2 ∨ j = 5 := by
    fin_cases j
    · exact .inl rfl
    · exact (h two.symm).elim
    · exact .inr (.inl rfl)
    · exact (ne rfl).elim
    · exact (h two.symm).elim
    exact .inr (.inr rfl)
  rcases cases with rfl|rfl|rfl
  · left
    funext j
    fin_cases j <;> simp [shore,colour,Dual.between,cycleWord,goal,two,u.symm,finish]
  · left
    funext j
    fin_cases j <;> simp [shore,colour,Dual.between,cycleWord,goal,finish]
  right
  funext j
  fin_cases j <;> simp [shore,colour,Dual.between,cycleWord,two,k,l]

end
end FourColor.Augment.Local.Port.Vertex.Tally.Duplex
