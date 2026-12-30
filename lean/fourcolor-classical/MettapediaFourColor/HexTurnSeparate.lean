import MettapediaFourColor.HexTurnReconcile
import MettapediaFourColor.LocalPortDivide

/-!
# The planar return at a disputed comparison
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Finset
variable {V I : Type} {G : SimpleGraph V} {D : V → Prop}
  {l p q : V → F2} {a b : I → Fin 3 → V} {k u : I → Fin 3}
  {M : I → Fin 3 → Prop} {d e : I → Fin 3 → F2} {i : I} {r : Fin 3}

open FourColor.Augment.Local Port.Dual

def slotA (i : Fin 3) : Fin 6 := ⟨2*i.val,by omega⟩
def slotB (i : Fin 3) : Fin 6 := slotA i + 3

def rim (x y : Fin 3 → V) : Fin 6 → V :=
  ![x 0,y 2,x 1,y 0,x 2,y 1]

theorem rim_a (x y : Fin 3 → V) (r) : rim x y (slotA r) = x r := by
  fin_cases r <;> rfl
theorem rim_b (x y : Fin 3 → V) (r) : rim x y (slotB r) = y r := by
  fin_cases r <;> rfl

/-- Cut just after the selected first site. If the second cut
returns immediately, it isolates the intervening opposite site.
Every later return separates the selected first pair. -/
private theorem interval_cases :
    ∀ k r : Fin 3, r ≠ k → ∀ e : Fin 6, e ≠ slotA k →
      (¬ (between (slotA k) e (slotA k) ↔ between (slotA k) e (slotA (step k)))) ∨
      (¬ (between (slotA k) e (slotB r) ↔ between (slotA k) e (slotB (step r)))) := by
  decide +kernel

/-- An outside endpoint may lie on several different rims. -/
def removeSites (G : SimpleGraph V) (S : V → Prop) : SimpleGraph V where
  Adj x y := ¬ S x ∧ ¬ S y ∧ G.Adj x y
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

theorem separate (x y : Fin 3 → V) (S : V → Prop)
    (divides : Divides (removeSites G S) (rim x y))
    (level : ∀ i, l (x i) = 0 ∧ l (y i) = 1) (k r : Fin 3) (ne : r ≠ k) :
    ∃ f, Quiet G S l f ∧ (gap (f ∘ x) k = 1 ∨ gap (f ∘ y) r = 1) := by
  let value := fun v : V => ((l v,0) : Ink)
  have read (u) : bit (0,1) (value u) = l u :=
    (show ∀ x : F2, bit (0,1) (x,0) = x by decide +kernel) _
  have jump : FourColor.Augment.Local.Port.Dual.Turn (value ∘ rim x y) (0,1) (slotA k) := by
    have d : slotA k + 1 = slotB (step (step k)) := by fin_cases k <;> rfl
    simp only [FourColor.Augment.Local.Port.Dual.Turn,Function.comp_apply,read,d,rim_a,rim_b,
      (level _).1,(level _).2]
    exact zero_ne_one
  obtain ⟨j,w,_,f,quiet,hit⟩ := divides value (0,1) _ jump
  refine ⟨f,fun _ _ a b e u => quiet ⟨a,b,e⟩ (by rw [read,read,u]),?_⟩
  have split (m n) (no : ¬ (between (slotA k) j m ↔ between (slotA k) j n)) :
      f (rim x y m) ≠ f (rim x y n) := by
    intro eq
    exact no ((hit m).symm.trans (by rw [eq]; exact hit n))
  rcases interval_cases k r ne j w with h|h
  · have eq := split _ _ h
    rw [rim_a,rim_a] at eq
    exact .inl ((f2_add_eq_one_iff_ne _ _).mpr eq)
  have eq := split _ _ h
  rw [rim_b,rim_b] at eq
  exact .inr ((f2_add_eq_one_iff_ne _ _).mpr eq)

end
end FourColor.HexTurn
