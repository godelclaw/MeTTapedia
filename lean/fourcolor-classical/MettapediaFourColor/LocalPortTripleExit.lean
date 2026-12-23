import MettapediaFourColor.LocalPortTriplePath
import MettapediaFourColor.LocalPortDirected

/-!
# An exit on the complementary shore of a single cut

A request fixes a nonzero difference and a turn. For every directed
reply we may choose either of the two colour pairs on the complement
of the returned interval. All components meeting the requested sites
are changed together.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Triple
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

abbrev change (w : Rim) (a : Ink) (i j : Fin 7) (b : F2) (t : Fin 7) :=
  if ¬ between i j t ∧ bit a (w t) = b then w t + a else w t

abbrev wins (w : Rim) (a : Ink) (i : Fin 7) :=
  a ≠ 0 ∧ Turn w a i ∧ ∀ j, Turn w a j → bit a (w i) ≠ bit a (w j) →
    fill (change w a i j 0) ∨ fill (change w a i j 1)

abbrev escape (w : Rim) := ∃ a i, wins w a i

theorem changes (w : Rim) (a : Ink) (i j : Fin 7) (b : F2) :
    Fits w (change w a i j b) a i j i j := by
  constructor
  · intro x
    unfold change
    split <;> simp
  intro x y ne eq bits same
  exfalso
  have act : ¬ between i j x ∧ bit a (w x) = b := by
    by_contra no
    apply ne
    exact ite_eq_right no
  have act' : ¬ between i j y ∧ bit a (w y) = b :=
    ⟨fun h => act.1 (same.mpr h),bits.symm.trans act.2⟩
  apply ne
  rw [change,ite_eq_left act]
  rw [change,ite_eq_left act'] at eq
  have h : a = 0 := add_left_cancel (eq.trans (add_zero _).symm)
  rw [h,add_zero]

theorem escape_route {w : Rim} (h : escape w) : DiskReaches fill w := by
  obtain ⟨a,i,nz,t,plan⟩ := h
  intro W _ H z ring p ok eq
  subst w
  obtain ⟨j,ne,y,m⟩ := ring.divides p a i t
  have go (b : F2) := realize ok nz m m (changes _ _ _ _ b)
  rcases plan j y (ring.direction ⟨ne.symm,m⟩) with f|f
  · obtain ⟨q,r,g⟩ := go 0
    exact ⟨q,r,g.symm ▸ f⟩
  obtain ⟨q,r,g⟩ := go 1
  exact ⟨q,r,g.symm ▸ f⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Triple
