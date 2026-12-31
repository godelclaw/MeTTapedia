import MettapediaFourColor.LocalPortOrbitExit
import MettapediaFourColor.LocalPortPriceWord

/-!
# Four interior vertices and three marked edges

Place the hub at index zero and its consecutive neighbours
X, Y, Z at indices one, two, three. The two possible exits go
to sites five and six on the exposed boundary.
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling.FiveSixFive
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment Pricing
open PlanarCuts.Measure PlanarCuts.Measure.Nine
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

abbrev S := Rolling.Site 9 4
def links : List (S × S) := [
  (.inr 1, .inl 8), (.inr 1, .inl 0), (.inr 1, .inl 1),
  (.inr 2, .inr 1), (.inr 2, .inl 1), (.inr 2, .inl 2), (.inr 2, .inl 3),
  (.inr 3, .inr 2), (.inr 3, .inl 3), (.inr 3, .inl 4), (.inr 3, .inl 5),
  (.inr 0, .inr 2), (.inr 0, .inr 3), (.inr 0, .inl 7), (.inr 0, .inl 8),
  (.inr 0, .inr 1), (.inr 0, .inl 5), (.inr 0, .inl 6)]

def patch : Rolling.Patch 9 4 := ⟨fun i j => (i,j) ∈ links ∨ (j,i) ∈ links⟩

def paint4 (x y z h : Ink) : Fin 4 → Ink := ![h,x,y,z]

variable {w : Nine.Rim} {c : Fin 4 → Ink} {s : S}

theorem all_links (P : S → S → Prop) (swap : ∀ i j, P i j → P j i) :
    (∀ ⦃i j⦄, patch.edge i j → P i j) ↔ ∀ e ∈ links, P e.1 e.2 := by
  constructor
  · rintro p ⟨i,j⟩ hi
    exact p (Or.inl hi)
  · rintro p i j (e|e)
    · exact p (i,j) e
    · exact swap _ _ (p (j,i) e)

theorem agree (w : Nine.Rim) (c : Fin 4 → Ink) (s : S) :
    patch.miss 0 s w c ↔
      c 0 = paste w c s ∧ ∀ e ∈ links,
        (paste w c e.1 = paste w c e.2 →
          (e.1 = .inr 0 ∧ e.2 = s) ∨ (e.2 = .inr 0 ∧ e.1 = s)) := by
  unfold Patch.miss
  apply and_congr_right'
  convert all_links (fun i j => paste w c i = paste w c j →
    (i = .inr 0 ∧ j = s) ∨ (j = .inr 0 ∧ i = s))
    (fun _ _ h e => (h e.symm).symm) using 1
  simp only [and_comm]

variable (w : Nine.Rim) (x y z h : Ink)

abbrev regular := allowX w x ∧ allowY w x y ∧ allowZ w y z ∧ clear w y z h

theorem finish :
    patch.accepts w (paint4 x y z h) ↔
      regular w x y z h ∧ h ≠ x ∧ h ≠ w 5 ∧ h ≠ w 6 := by
  unfold Patch.accepts
  rw [all_links _ (fun _ _ => Ne.symm)]
  simp [regular,allowX,allowY,allowZ,clear,links,paste,paint4,and_assoc]

theorem missX :
    patch.miss 0 (.inr 1) w (paint4 x y z h) ↔
      h = x ∧ regular w x y z h ∧ h ≠ w 5 ∧ h ≠ w 6 := by
  rw [agree]
  simp [regular,allowX,allowY,allowZ,clear,links,paste,paint4,and_assoc]

theorem missU :
    patch.miss 0 (.inl 5) w (paint4 x y z h) ↔
      h = w 5 ∧ regular w x y z h ∧ h ≠ x ∧ h ≠ w 6 := by
  rw [agree]
  simp [regular,allowX,allowY,allowZ,clear,links,paste,paint4,and_assoc]

theorem missV :
    patch.miss 0 (.inl 6) w (paint4 x y z h) ↔
      h = w 6 ∧ regular w x y z h ∧ h ≠ x ∧ h ≠ w 5 := by
  rw [agree]
  simp [regular,allowX,allowY,allowZ,clear,links,paste,paint4,and_assoc]

end FourColor.Augment.Local.Port.Dual.Rolling.FiveSixFive
