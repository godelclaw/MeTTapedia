import MettapediaFourColor.StraightClearPair
import MettapediaFourColor.StraightCompress

/-!
# Three lists of roots for an opened five-six contact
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

open Rigid
variable {s} (t : s.Seat) {q : s.Label → Ink}
local notation "f" => (q ∘ s.label)
local notation "U" => (s.l 0)
local notation "J" => (s.l 1)
local notation "B" => s.last

include t in
theorem three_tints (ok : Vertex.Proper s.quotient q) (bad : ¬s.FixedOutside q) :
    f U ≠ f J ∧ f U ≠ f B ∧ f J ≠ f B := by
  obtain ⟨proper,both⟩ := exposed t (s.read q ok)
  have no := (fixed_iff t ok).not.mp bad
  refine ⟨proper (s.window t).uj,?_,proper (s.window t).jb⟩
  rcases Window.obstruction proper both no with a|a
  · have eq : f U = f (s.r 0) := both.1
    have m : f B = f s.z := a.1
    rw [eq,m]
    exact proper (s.window t).vz
  have m : f B = f s.w := a.1
  rw [m]
  exact (proper (s.window t).wu).symm

include t in
theorem lists (ok : Vertex.Proper s.quotient q) (solid : Solid s.quotient q)
    (bad : ¬s.FixedOutside q) :
    Roots (Vertex.chains s.opened f (f U + f B)) [s.c 0,s.c 1,U,s.r 0,J,s.r 1] ∧
    Roots (Vertex.chains s.opened f (f U + f J)) [s.c 0,s.c 1,U,s.r 0,B] ∧
    Roots (Vertex.chains s.opened f (f J + f B)) [s.c 0,s.c 1,U,s.r 0,J] := by
  obtain ⟨uj,ub,jb⟩ := three_tints t ok bad
  have a := (exposed t (s.read q ok)).2
  have b : f J = f (s.r 1) := a.2
  have c : f U = f (s.r 0) := a.1
  refine ⟨?_,?_,?_⟩
  · refine reach_roots t solid ok ub ((ink_zero _ _).not.mpr ub) _ (by simp) (by simp)
      ⟨J,by simp,.refl _⟩ ⟨s.r 1,by simp,.refl _⟩ ?_
    exact fun e => (jb (add_left_cancel e.symm)).elim
  · refine reach_roots t solid ok ub ((ink_zero _ _).not.mpr uj) _ (by simp) (by simp)
      ⟨U,by simp,?_⟩ ⟨s.r 0,by simp,?_⟩ (by simp)
    · exact (show (Vertex.chains s.opened f (f U + f J)).Adj U J from
        ⟨(s.window t).uj,rfl⟩).reachable
    exact (show (Vertex.chains s.opened f (f U + f J)).Adj (s.r 0) (s.r 1) from
      ⟨(s.window t).kv.symm,by rw [c,b]⟩).reachable
  refine reach_roots t solid ok ub ((ink_zero _ _).not.mpr jb) _ (by simp) (by simp)
    ⟨J,by simp,.refl _⟩ ⟨J,by simp,?_⟩ ?_
  · have i : (Vertex.chains s.opened f (f J + f B)).Adj J B := ⟨(s.window t).jb,rfl⟩
    have j : (Vertex.chains s.opened f (f J + f B)).Adj B (s.r 1) :=
      ⟨(s.window t).bk,by rw [b,add_comm]⟩
    exact i.reachable.trans j.reachable
  intro e
  have eq : f J + f B = f U + f J := e
  rw [add_comm (f U)] at eq
  exact (ub (add_left_cancel eq.symm)).elim

end Strip

end
end FourColor.Augment.Local.Straight
