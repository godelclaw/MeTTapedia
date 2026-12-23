import MettapediaFourColor.LocalPortBridgeLoop

/-!
# Every alternating contraction enters or escapes

Coalesce the alternate neighbours 0,j,2 of h. Their common
colour is named 0. If the three other neighbours are not distinct
there is an immediate filling. Otherwise name them A,C,B along
the spokes to 1,x,y. There are five possible remaining rim words.
-/
namespace FourColor.Augment.Local.Port.Dual.PlanarCuts
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Bridge
open Measure
variable {b : Measure 8}

abbrev seed (w : W) :=
  w 0 = 0 ∧ w 1 = A ∧ w 2 = 0 ∧
  w 3 ≠ 0 ∧ w 3 ≠ C ∧ w 4 ≠ 0 ∧ w 4 ≠ C ∧
  w 5 ≠ 0 ∧ w 6 ≠ 0 ∧ w 6 ≠ B ∧ w 7 ≠ 0 ∧ w 7 ≠ B

abbrev left : W := ![0,A,0,A,B,C,A,C]
abbrev left' : W := ![0,A,0,A,C,B,0,B]
abbrev right : W := ![0,A,0,B,A,B,C,A]
abbrev right' : W := ![0,A,0,B,0,B,C,A]

private theorem feeds (avoid : ∀ q, 0 < b.mass q → ¬fill q) :
    (¬0 < b.mass left) ∧ (¬0 < b.mass right) := by
  have move (u v : W) (a : Ink) (t : Mask) (nz : a ≠ 0)
      (f : directs fill u a t) (e : ∀ i, paint u a t i = v i) : b.mass u ≤ b.mass v := by
    rw [← funext e]
    exact (push avoid nz f).mass_le nz
  have l₁ := move left left' A ![0,0,0,0,1,1,1,1] (by decide)
    (by unfold directs changes; decide +kernel) (by decide +kernel)
  have l₂ := move left' entry C ![0,0,0,1,0,1,0,1] (by decide)
    (by unfold directs changes; decide +kernel) (by decide +kernel)
  have r₁ := move right right' A ![0,0,0,0,1,0,0,0] (by decide)
    (by unfold directs changes; decide +kernel) (by decide +kernel)
  have r₂ := move right' entry C ![0,0,0,0,1,1,1,0] (by decide)
    (by unfold directs changes; decide +kernel) (by decide +kernel)
  exact ⟨fun h => one_way avoid (lt_of_lt_of_le h (l₁.trans l₂)),
    fun h => one_way avoid (lt_of_lt_of_le h (r₁.trans r₂))⟩

abbrev first : W := ![0,A,0,A,B,A,C,A]
abbrev second : W := ![0,A,0,B,A,B,A,C]
abbrev third : W := ![0,A,0,B,A,C,A,C]
abbrev aux₁ : W := ![0,A,0,A,B,0,C,A]
abbrev aux₂ : W := ![0,A,0,C,B,0,C,A]
abbrev aux₃ : W := ![0,A,0,B,C,0,C,A]

abbrev takes (v w : W) := fill w ∨ ∀ i, w i = v i

private theorem stops (avoid : ∀ q, 0 < b.mass q → ¬fill q) :
    (¬0 < b.mass first) ∧ (¬0 < b.mass second) ∧ (¬0 < b.mass third) := by
  have more (v) (h : ¬0 < b.mass v) : ∀ q, 0 < b.mass q → ¬takes v q := by
    intro q pos alt
    rcases alt with a|a
    · exact avoid q pos a
    exact h (funext a ▸ pos)
  have z₃ : ¬0 < b.mass aux₃ := forbid (a := C) (i := 0) avoid
    (by decide) (by decide) (by decide +kernel)
  have z₂ : ¬0 < b.mass aux₂ := forbid (a := A) (i := 2) (more _ z₃)
    (by decide) (by decide) (by decide +kernel)
  have z₁ : ¬0 < b.mass aux₁ := forbid (a := B) (i := 0) (more _ z₂)
    (by decide) (by decide) (by decide +kernel)
  exact ⟨forbid (a := A) (i := 3) (more _ z₁) (by decide) (by decide) (by decide +kernel),
    forbid (a := A) (i := 2) avoid (by decide) (by decide) (by decide +kernel),
    forbid (a := A) (i := 2) avoid (by decide) (by decide) (by decide +kernel)⟩

abbrev five (w : W) :=
  (∀ i, w i = first i) ∨ (∀ i, w i = second i) ∨ (∀ i, w i = third i) ∨
  (∀ i, w i = left i) ∨ (∀ i, w i = right i)

private theorem cases5 :
    ∀ x : Ink, x ≠ 0 → x ≠ C → ∀ y : Ink, y ≠ 0 → y ≠ C → x ≠ y →
    ∀ z : Ink, z ≠ 0 → y ≠ z → ∀ u : Ink, u ≠ 0 → u ≠ B → z ≠ u →
    ∀ v : Ink, v ≠ 0 → v ≠ B → u ≠ v → five ![0,A,0,x,y,z,u,v] := by
  decide +kernel

theorem solve {w : W} (s : seed w) (pos : 0 < b.mass w) :
    ∃ q, 0 < b.mass q ∧ fill q := by
  by_contra no
  have avoid : ∀ q, 0 < b.mass q → ¬fill q := fun q h a => no ⟨q,h,a⟩
  obtain ⟨a,c,d,e,f,g,h,i,j,k,l,m⟩ := s
  have ok := b.proper pos
  have r : ![0,A,0,w 3,w 4,w 5,w 6,w 7] = w := by
    funext u
    fin_cases u
    · exact a.symm
    · exact c.symm
    · exact d.symm
    all_goals rfl
  have choices := cases5 _ e f _ g h (ok 3) _ i (ok 4) _ j k (ok 5) _ l m (ok 6)
  rw [r] at choices
  obtain ⟨u,v,t⟩ := stops avoid
  obtain ⟨x,y⟩ := feeds avoid
  rcases choices with s|s|s|s|s <;> rw [funext s] at pos <;> contradiction

end Bridge
end
end FourColor.Augment.Local.Port.Dual.PlanarCuts
