import MettapediaFourColor.StraightFacing

/-!
# No repeated vertex on the seven-site boundary
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation
open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

namespace Strip
variable (s : Strip G 1)

namespace Facing
open Dual.Moment
variable {s} {R : Data G} (t : s.Seat) (f : s.Facing R)
local notation "r" => Window.rim (window s t)

include f in
theorem distinct [G.LocallyFinite] (geo : WheelGeometricDomain.Data R) :
    Function.Injective r := by
  let row : Fin 6 → V := ![s.c 0,s.l 0,s.l 1,s.last,s.r 1,s.r 0]
  have front (i : Fin 7) (h : i ≠ 3 ∧ i ≠ 4) :
      ∃ j : Fin 6, row j = r i ∧ (j.val + 4) % 7 = i.val := by
    fin_cases i
    exacts [⟨3,rfl,rfl⟩,⟨4,rfl,rfl⟩,⟨5,rfl,rfl⟩,(h.1 rfl).elim,
      (h.2 rfl).elim,⟨1,rfl,rfl⟩,⟨2,rfl,rfl⟩]
  have back (i : Fin 7) (h : i = 3 ∨ i = 4) : ¬G.Adj (s.c 1) (r i) := by
    rcases h with rfl|rfl
    · exact f.five.no_chord geo 1 3 (by decide) (by decide)
    exact f.five.no_chord geo 1 4 (by decide) (by decide)
  intro i j eq
  by_cases a : i = 3 ∨ i = 4
  · by_cases b : j = 3 ∨ j = 4
    · have diff := (s.window t).zw.ne
      rcases a with rfl|rfl <;> rcases b with rfl|rfl
      exacts [rfl,(diff eq).elim,(diff eq.symm).elim,rfl]
    obtain ⟨l,e,_⟩ := front j (not_or.mp b)
    have edge : G.Adj (s.c 1) (row l) := f.six.spoke l
    exact (back i a (by rwa [eq,←e])).elim
  obtain ⟨k,d,h⟩ := front i (not_or.mp a)
  by_cases b : j = 3 ∨ j = 4
  · have edge : G.Adj (s.c 1) (row k) := f.six.spoke k
    exact (back j b (by rwa [←eq,←d])).elim
  obtain ⟨l,e,h'⟩ := front j (not_or.mp b)
  have kl : k = l := f.six.dist (d.trans (eq.trans e.symm))
  subst l
  exact Fin.ext (h.symm.trans h')

end Facing

end Strip

end
end FourColor.Augment.Local.Straight
