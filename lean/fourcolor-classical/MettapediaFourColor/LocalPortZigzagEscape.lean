import MettapediaFourColor.LocalPortZigzagRecognize

/-!
# One internal zero suffices and the sharp binary alternative
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Zigzag
open Rails

variable {x a : Colour} {l r : Ribbon}

theorem Line.idle (a : Colour) (h : a ∉ l) : Line a a l l := by
  induction l with
  | nil => exact .nil _
  | cons x l ih =>
    rw [List.mem_cons,not_or] at h
    exact .step ⟨h.1,.inl ⟨rfl,rfl⟩⟩ (ih h.2)

theorem rotate_once (h : a ∉ l) : Row l (l.rotate 1) :=
  Row.reverse ⟨a,Line.idle a h⟩

theorem rotations (h : a ∉ l) (n : ℕ) : Passage n l (l.rotate n) := by
  induction n generalizing l with
  | zero => rw [List.rotate_zero]; exact .nil _
  | succ n ih =>
    have t := ih (l := l.rotate 1) (by rwa [List.mem_rotate])
    rw [List.rotate_rotate,Nat.add_comm 1 n] at t
    exact .step (rotate_once h) t

/-- An exact decision rule for paths through an unrestricted number of rings. -/
theorem reachable : (∃ n, Passage n l r) ↔
    l.Perm r ∧ (Rich l ∨ ∃ j, r = l.rotate j) := by
  constructor
  · rintro ⟨n,h⟩
    refine ⟨h.perm,?_⟩
    by_cases v : Rich l
    · exact .inl v
    unfold Rich at v
    push Not at v
    obtain ⟨a,d⟩ := v
    exact .inr (h.binary d)
  rintro ⟨e,g⟩
  by_cases u : Rich l
  · exact ⟨_,mixing u e le_rfl⟩
  obtain ⟨k,rfl⟩ := g.resolve_left u
  unfold Rich at u
  push Not at u
  obtain ⟨a,d⟩ := u
  exact ⟨_,rotations d k⟩

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k n : ℕ}

theorem Profile.escape (p : Profile G k n) (g : Geometry G)
    (long : k * (k - 1) ≤ n + 1)
    {i j : V} {f : Sym2 V → Ink} (h : Single G i j f)
    (hi : ¬p.caps i) (hj : ¬p.caps j) : TaitColorable G := by
  obtain ⟨w,z,t⟩ := cross g (p.separate g) p.width (cap_of_single (p.frame g) h hi hj) _ long
  exact ((p.belt g).stack g).complete g z t

end Zigzag

end
end FourColor.Augment.Local.Port.Height
