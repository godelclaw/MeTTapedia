import MettapediaFourColor.LocalPortDiamondRim

/-!
# Reorienting a rim and changing one shore of a cut
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Diamond

open Fin.NatCast

abbrev standard (w : Rim) := fix (w 0) (w 1) ∘ w
abbrev Same (w v : Rim) :=
  ∃ s : Fin 4, let u := standard (w ∘ perm s)
              (∀ i, u i = v i) ∨ ∀ i, fix 0 0 (u i) = v i

/-- Select either colour pair or both inside the interval. -/
abbrev change (w : Rim) (a : Ink) (i j : Fin 8) (b : Option F2) (t : Fin 8) :=
  if between i j t ∧ (b = none ∨ b = some (bit a (w t))) then w t + a else w t

theorem changes (w : Rim) (a : Ink) (i j : Fin 8) (b : Option F2) :
    Fits w (change w a i j b) a i j i j := by
  constructor
  · intro x
    unfold change
    split <;> simp
  intro x y ne eq bits same
  exfalso
  have act : between i j x ∧ (b = none ∨ b = some (bit a (w x))) := by
    by_contra no
    apply ne
    exact ite_eq_right no
  have act' : between i j y ∧ (b = none ∨ b = some (bit a (w y))) :=
    ⟨same.mp act.1,by rw [← bits]; exact act.2⟩
  apply ne
  rw [change,ite_eq_left act]
  rw [change,ite_eq_left act'] at eq
  have h : a = 0 := add_left_cancel (eq.trans (add_zero _).symm)
  rw [h,add_zero]

abbrev Wins (w : Rim) (a : Ink) (i : Fin 8) (stop : Rim → Prop) :=
  a ≠ 0 ∧ Turn w a i ∧ ∀ j, j ≠ i → Turn w a j →
    stop (change w a i j none) ∨ stop (change w a i j (some 0)) ∨
      stop (change w a i j (some 1))

variable {W : Type} {H : SimpleGraph W} {z : Fin 8 → W}
  {p q : W → Ink} {S : Finset (W → Ink)} {w v : Rim}
variable [Finite W]

theorem same (cl : Closed H S) (a : Seen S z w) (t : Same w v) : Seen S z v := by
  obtain ⟨s,t⟩ := t
  have h : Seen S z (standard (w ∘ perm s)) := name cl (turn a s) _ _
  rcases t with e|e
  · exact (funext e : standard (w ∘ perm s) = v) ▸ h
  exact (funext e : fix 0 0 ∘ standard (w ∘ perm s) = v) ▸ name cl h 0 0

theorem use_cut (disk : Divides H z) (cl : Closed H S)
    {a : Ink} {i : Fin 8} {stop : Rim → Prop} (go : Wins w a i stop)
    (last : ∀ u, Seen S z u → ¬ stop u) : ¬ Seen S z w := by
  rintro ⟨p,hp,s,rfl⟩
  obtain ⟨nz,t,play⟩ := go
  obtain ⟨j,ne,y,m⟩ := order disk s p a i t
  have lose (b : Option F2) : ¬ stop (change (p ∘ z ∘ perm s) a i j b) := by
    obtain ⟨q,r,g⟩ := realize (cl.good p hp) nz m m (changes _ _ _ _ b)
    exact last _ ⟨q,keep cl hp r,s,g⟩
  exact (play j ne y).elim (lose _) (fun h => h.elim (lose _) (lose _))

theorem follow (disk : Divides H z) (cl : Closed H S)
    (no : ∀ p ∈ S, ¬Fill (p ∘ z)) {a : Ink} {i : Fin 8}
    (go : Wins w a i (fun u => Fill u ∨ Same u v)) (prev : ¬ Seen S z v) :
    ¬ Seen S z w :=
  use_cut disk cl go fun _ h e => e.elim (blocked no h) (fun u => prev (same cl h u))

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
