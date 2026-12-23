import MettapediaFourColor.LocalPortSwitch

/-!
# Detecting permanent failure

At a stalled field the two left arms have the same colour. A finishing
exchange exists precisely when one active pairing disconnects them.
For permanent failure the test has to hold at every reachable stalled
field. This quantifier includes the fields with different colours on
the two sides.
-/
namespace FourColor.Augment.Local.Port
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {x y u v : V}
  {f h : Sym2 V → Ink}

def Locked (G : SimpleGraph V) (x y : V) (f : Sym2 V → Ink) :=
  ∀ h, Walk G x y f h → Single G x y h

def Returns (G : SimpleGraph V) (x y : V) (f : Sym2 V → Ink) (u v : V) :=
  ∀ a : Ink, a ≠ 0 → f s(x,u) ≠ a → (strand G x y f a).Reachable u v

theorem Locked.single (k : Locked G x y f) : Single G x y f := k _ .refl

theorem Locked.along (k : Locked G x y f) (w : Walk G x y f h) : Locked G x y h :=
  fun _ d => k _ (w.trans d)

theorem lock_iff_of_walk (o : Opened G x y f) (w : Walk G x y f h) :
    Locked G x y f ↔ Locked G x y h :=
  ⟨fun k => k.along w,fun k => k.along (reverse o w)⟩

variable [Fintype V] [DecidableRel G.Adj] [DecidableEq V]

theorem lock_iff (o : Opened G x y f) (g : Geometry G) :
    Locked G x y f ↔ ¬∃ h, Walk G x y f h ∧ amount G h x ≠ 0 := by
  refine ⟨fun k ⟨h,w,z⟩ => z (((preserved o w).stalled g).mpr (k _ w)),?_⟩
  intro n h w
  exact ((preserved o w).stalled g).mp (Classical.byContradiction fun z => n ⟨h,w,z⟩)

omit [DecidableEq V] in
theorem one_test (g : Geometry G) (s : Single G x y f)
    (xu : G.Adj x u) (xv : G.Adj x v) (yu : y ≠ u) (yv : y ≠ v) (uv : u ≠ v) :
    Returns G x y f u v ↔ ∀ h, Move G x y f h → Single G x y h := by
  classical
  have eq := s.same g xu yu.symm xv yv.symm
  constructor
  · rintro back h ⟨a,r,c⟩
    have o := c.opened (entry s)
    apply (o.stalled g).mp
    by_contra z
    apply (o.split g xu xv yu yv uv).mp z
    rw [c.arm xu yu,c.arm xv yv,← eq]
    by_cases b : f s(x,u) = a
    · simp [b,exchangeInk]
    have w := back a c.colour b
    have e : (strand G x y f a).Reachable r u ↔ (strand G x y f a).Reachable r v :=
      ⟨fun h => h.trans w,fun h => h.trans w.symm⟩
    simp only [e]
    split <;> rfl
  intro all a z ne
  have c := turn_change (entry s) z (show Interior x y u from ⟨xu.ne.symm,yu.symm⟩)
  have q := (all _ ⟨a,u,c⟩).same g xu yu.symm xv yv.symm
  by_contra apart
  rw [c.arm xu yu,c.arm xv yv,← eq,ite_eq_left (.refl _),ite_eq_right apart] at q
  exact (show ∀ a b : Ink, a ≠ 0 → b ≠ 0 → b ≠ a → exchangeInk a b ≠ b
    by decide +kernel) _ _ z (s.arm xu yu.symm) ne q

omit [DecidableEq V] in
theorem returns_iff_locked (g : Geometry G) (s : Single G x y f)
    (xu : G.Adj x u) (xv : G.Adj x v) (yu : y ≠ u) (yv : y ≠ v) (uv : u ≠ v) :
    (∀ h, Walk G x y f h → Single G x y h → Returns G x y h u v) ↔ Locked G x y f := by
  constructor
  · intro test h w
    induction w with
    | refl => exact s
    | tail before step ih =>
      exact (one_test g ih xu xv yu yv uv).mp (test _ before ih) _ step
  intro k h w t
  exact (one_test g t xu xv yu yv uv).mpr fun _ step => k _ (w.tail step)

omit [DecidableEq V] in
theorem Locked.returns (k : Locked G x y f) (g : Geometry G)
    (xu : G.Adj x u) (xv : G.Adj x v) (yu : y ≠ u) (yv : y ≠ v) (uv : u ≠ v) :
    Returns G x y f u v :=
  (one_test g k.single xu xv yu yv uv).mpr fun _ m => k _ (.single m)

omit [DecidableEq V] in
theorem gain_of_unlocked {p : V → F2} {D : Finset V} (g : Geometry G) (n : Narrow G p D)
    (s : Single G x y f) (e : ¬Locked G x y f) : ∃ q, Better G p q := by
  classical
  obtain ⟨h,w,z⟩ := Classical.byContradiction fun t => e ((lock_iff (entry s) g).mpr t)
  exact gain g n s w z

end
end FourColor.Augment.Local.Port
