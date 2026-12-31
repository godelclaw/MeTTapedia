import MettapediaFourColor.LocalPortOrbitExit
import MettapediaFourColor.LocalPortDecagonBalance

/-!
# Five internal vertices of a decagonal disk
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling.Confluence
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment Pricing
open PlanarCuts.Measure PlanarCuts.Measure.Decagon
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

abbrev S := Rolling.Site 10 5

def links : List (S × S) := [
  (.inr 1, .inl 9), (.inr 1, .inl 0), (.inr 1, .inl 1),
  (.inr 2, .inr 1), (.inr 2, .inl 1), (.inr 2, .inl 2), (.inr 2, .inl 3),
  (.inr 3, .inl 3), (.inr 3, .inl 4), (.inr 3, .inl 5),
  (.inr 4, .inr 3), (.inr 4, .inl 5), (.inr 4, .inl 6), (.inr 4, .inl 7),
  (.inr 0, .inr 2), (.inr 0, .inr 3), (.inr 0, .inl 7), (.inr 0, .inl 9),
  (.inr 0, .inr 1), (.inr 2, .inr 3), (.inr 0, .inr 4), (.inr 0, .inl 8)]

def patch : Rolling.Patch 10 5 := ⟨fun i j => (i,j) ∈ links ∨ (j,i) ∈ links⟩

def paint5 (p a b q h : Ink) : Fin 5 → Ink := ![h,p,a,b,q]

theorem all_links (P : S → S → Prop) (swap : ∀ i j, P i j → P j i) :
    (∀ ⦃i j⦄, patch.edge i j → P i j) ↔ ∀ e ∈ links, P e.1 e.2 := by
  constructor
  · rintro p ⟨i,j⟩ hi
    exact p (Or.inl hi)
  · rintro p i j (e|e)
    · exact p (i,j) e
    · exact swap _ _ (p (j,i) e)

theorem agree (r : Fin 5) (w : Decagon.Rim) (c : Fin 5 → Ink) (s : S) :
    patch.miss r s w c ↔
      c r = paste w c s ∧ ∀ e ∈ links,
        (paste w c e.1 = paste w c e.2 →
          (e.1 = .inr r ∧ e.2 = s) ∨ (e.2 = .inr r ∧ e.1 = s)) := by
  unfold Patch.miss
  apply and_congr_right'
  convert all_links (fun i j => paste w c i = paste w c j →
    (i = .inr r ∧ j = s) ∨ (j = .inr r ∧ i = s))
    (fun _ _ h e => (h e.symm).symm) using 1
  simp only [and_comm]

variable (w : Decagon.Rim) (p a b q h : Ink)

abbrev regular := allowsP w p ∧ allowsA w p a ∧ allowsB w b ∧ allowsQ w b q ∧ clear w a b h

theorem finish :
    patch.accepts w (paint5 p a b q h) ↔
      regular w p a b q h ∧ h ≠ p ∧ a ≠ b ∧ h ≠ q ∧ h ≠ w 8 := by
  unfold Patch.accepts
  rw [all_links _ (fun _ _ => Ne.symm)]
  simp [regular,allowsP,allowsA,allowsB,allowsQ,clear,links,paste,paint5,and_assoc]

theorem missP :
    patch.miss 0 (.inr 1) w (paint5 p a b q h) ↔
      h = p ∧ regular w p a b q h ∧ a ≠ b ∧ h ≠ q ∧ h ≠ w 8 := by
  rw [agree]
  simp [regular,allowsP,allowsA,allowsB,allowsQ,clear,links,paste,paint5,and_assoc]

theorem missMiddle :
    patch.miss 2 (.inr 3) w (paint5 p a b q h) ↔
      a = b ∧ regular w p a b q h ∧ h ≠ p ∧ h ≠ q ∧ h ≠ w 8 := by
  rw [agree]
  simp [regular,allowsP,allowsA,allowsB,allowsQ,clear,links,paste,paint5,and_assoc]

theorem missQ :
    patch.miss 0 (.inr 4) w (paint5 p a b q h) ↔
      h = q ∧ regular w p a b q h ∧ h ≠ p ∧ a ≠ b ∧ h ≠ w 8 := by
  rw [agree]
  simp [regular,allowsP,allowsA,allowsB,allowsQ,clear,links,paste,paint5,and_assoc]

theorem missV :
    patch.miss 0 (.inl 8) w (paint5 p a b q h) ↔
      h = w 8 ∧ regular w p a b q h ∧ h ≠ p ∧ a ≠ b ∧ h ≠ q := by
  rw [agree]
  simp [regular,allowsP,allowsA,allowsB,allowsQ,clear,links,paste,paint5,and_assoc]

end FourColor.Augment.Local.Port.Dual.Rolling.Confluence
