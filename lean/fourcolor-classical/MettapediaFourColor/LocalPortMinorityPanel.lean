import MettapediaFourColor.LocalPortMinoritySigned

/-!
# Splitting the decagon into two five-letter words

Both words have to read as proper pentagons using all four colours.
The second indicator also asks for equal first letters across the
diameter. The splitting position is a parameter.
-/
namespace FourColor.Augment.Local.Port.Dual.Minority
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Fifths
open Board

def start (k : Id) : Fin 10 := ⟨k.val, by omega⟩
def site (k : Id) (d : Fin 10) (i : Id) := start k + d + start i
abbrev Panel (k : Id) (d : Fin 10) (w : Rim) :=
  w (site k d 0) ≠ w (site k d 4) ∧ ∀ c, ∃ i, w (site k d i) = c

abbrev Pairing (k : Id) (w : Rim) :=
  Proper w ∧ Panel k 0 w ∧ Panel k 5 w

abbrev Test (t : Bool) (k : Id) (w : Rim) :=
  Pairing k w ∧ (t = true → w (start k) = w (start k + 5))

def model (t : Bool) (k : Id) (w : Rim) : ℤ :=
  if Test t k w then 1 else 0

theorem many (k : Id) (w : Rim) (p : Pairing k w) : Many w := by
  intro c
  obtain ⟨i,left⟩ := p.2.1.2 c
  obtain ⟨j,right⟩ := p.2.2.2 c
  exact ⟨_,_,(show ∀ k i j, site k 0 i ≠ site k 5 j by decide +kernel) k i j,left,right⟩

theorem model_live (t k) : Restricted (model t k) := by
  intro w h
  have p : Test t k w := by
    by_contra no
    exact h (ite_eq_right no)
  exact ⟨p.1.1,many _ _ p.1⟩

theorem panel_rename (e : Equiv.Perm Ink) (k d) (w : Rim) :
    Panel k d (e ∘ w) ↔ Panel k d w := by
  simp only [Panel,Function.comp_apply,ne_eq,e.injective.eq_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h c
    obtain ⟨i,hi⟩ := h (e c)
    exact ⟨i,e.injective hi⟩
  intro h c
  obtain ⟨x,rfl⟩ := e.surjective c
  obtain ⟨i,rfl⟩ := h x
  exact ⟨i,rfl⟩

theorem model_name (t k) : Anonymous (model t k) := by
  intro e w
  simp only [model,Test,Pairing,panel_rename,Proper,Function.comp_apply,ne_eq,e.injective.eq_iff]

def panel (k : Id) (d : Fin 10) :=
  separate (r := 9) (site k d 0) (site k d 4) &&&
  every 9 fun c => someAt fun i => Board.name (r := 9) c (site k d i)

def board (t : Bool) (k : Id) :=
  ((Board.ring 9 &&& panel k 0) &&& panel k 5) &&&
    (if t then Board.drop 9 (separate (r := 9) (start k) (start k + 5)) else one 9)

theorem at_panel (x : Row 9) (k d) :
    Lit x (panel k d) ↔ Panel k d (Board.row x) := by
  simp only [panel,lit_and,lit_every,lit_some,lit_name,lit_separate,Panel]
  apply and_congr_right
  intro _
  constructor
  · intro h c
    obtain ⟨j,rfl⟩ := onto c
    exact h j
  exact fun h k => h (letter k)

theorem at_board (x : Row 9) (t k) :
    Lit x (board t k) ↔ Test t k (Board.row x) := by
  cases t <;> simp [board,at_panel,Test,Pairing,and_assoc]

theorem shows (t k) : Shows (r := 9) (model t k) (board t k) := by
  intro x
  classical
  rw [cost_eq,at_board]
  simp [model]

end Fifths

end
end FourColor.Augment.Local.Port.Dual.Minority
