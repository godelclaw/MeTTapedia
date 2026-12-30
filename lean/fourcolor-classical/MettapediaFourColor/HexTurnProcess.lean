import MettapediaFourColor.HexTurnTip

/-!
# Processing the ends in any order
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open FourColor.Augment.Local.Port.Wheel.Parallel
open FourColor.Augment.Local.Port.Dual.Moment
open FourColor.Augment.Local.Port.Dual
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {l r p q : V → F2} {x y u v : V} {z : Fin 5 → V} {c : F2}

variable {f : V → F2}

theorem shift_ne (np : p u ≠ p v) (eq : f u = f v) : (p+f) u ≠ (p+f) v := by
  rw [Pi.add_apply,Pi.add_apply,eq]
  exact fun v => np (add_right_cancel v)

theorem Shading.rephase (s : Shading G r 1 q) (e : r x = 0)
    (t : Quiet G (· = x) r f) : Shading G r 1 (q+f) := by
  intro u v a b c
  have off (w) (d : r w = 1) : w ≠ x := fun v => zero_ne_one
    (e.symm.trans ((congrArg r v.symm).trans d))
  exact shift_ne (s a b c) (t (off _ b) (off _ c) a (b.trans c.symm))

theorem OutsideShade.rephase (s : OutsideShade G l r 0 p) (e : Mark l r x)
    (t : Quiet G (· = x) r f) : OutsideShade G l r 0 (p+f) := by
  intro u v a b uv c d
  exact shift_ne (s a b uv c d)
    (t (by rintro rfl; exact e a) (by rintro rfl; exact e b) uv (c.trans d.symm))

theorem CoverAt.rephase (s : CoverAt G l r 0 p y) (ny : y ≠ x) (ry : r y = 0)
    (dx : Mark l r x) (t : Quiet G (· = x) r f) : CoverAt G l r 0 (p+f) y := by
  intro u v a b fu fv j k
  have i := t ny (by rintro rfl;exact dx fu) a (ry.trans j.symm)
  have m := t ny (by rintro rfl;exact dx fv) b (ry.trans k.symm)
  rw [Pi.add_apply,Pi.add_apply,s a b fu fv j k,← i,← m]

/-- Each new zero comparison can be made in any order if a suitable
component cut exists at every zero tip. -/
theorem process_given
    (middle : ∀ ⦃x⦄, Mark l r x → r x = 0 → ¬ Tip G l r x → CoverAt G l r 0 p x)
    (free : ∀ ⦃x⦄, Mark l r x → r x = 0 → Tip G l r x → Freedom G l r 0 x)
    (hp : Shading G l 0 p) (A : Finset V) :
    ∃ q, OutsideShade G l r 0 q ∧
      ∀ x ∈ A, Mark l r x → r x = 0 → CoverAt G l r 0 q x := by
  classical
  have aux (T : Finset V) : ∃ q, OutsideShade G l r 0 q ∧
      ∀ x, Mark l r x → r x = 0 → (x ∈ T ∨ ¬ Tip G l r x) → CoverAt G l r 0 q x := by
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨p,hp.from_left,fun x d r b => middle d r
        (b.resolve_left (Finset.notMem_empty _))⟩
    | @insert x T _ ih =>
      obtain ⟨q,b,u⟩ := ih
      by_cases ok : Mark l r x ∧ r x = 0 ∧ Tip G l r x
      · obtain ⟨dx,rx,t⟩ := ok
        obtain ⟨f,w,c⟩ := free dx rx t q
        refine ⟨q+f,b.rephase dx w,?_⟩
        intro y dy ry m
        by_cases e : y = x
        · rw [e]
          exact c
        have a := u y dy ry (by simpa [e] using m)
        exact a.rephase e ry dx w
      refine ⟨q,b,?_⟩
      intro y dy ry m
      apply u y dy ry
      by_cases tip : Tip G l r y
      · refine .inl ((Finset.mem_insert.mp (m.resolve_right (not_not.mpr tip))).resolve_left ?_)
        rintro rfl
        exact ok ⟨dy,ry,tip⟩
      exact .inr tip
  obtain ⟨q,b,u⟩ := aux A
  exact ⟨q,b,fun x a d e => u x d e (.inl a)⟩

variable [G.LocallyFinite] [Finite V] (geo : WheelGeometricDomain.Data R)
  (h : Wires G l r) (disks : DiskCuts R) (best : Nearest G l r)
include geo h disks best

theorem Wires.free_left (dx : Mark l r x) (z : r x = 0)
    (t : Tip G l r x) : Freedom G l r 0 x := by
  refine (h.tip_freedom geo disks dx t).resolve_right ?_
  intro f
  obtain ⟨q,hq⟩ := best.1.shades
  obtain ⟨g,b,c⟩ := f q
  exact h.forbid geo best dx z t (hq.rephase z b) c

omit disks best in
theorem Wires.process_with
    (free : ∀ ⦃x⦄, Mark l r x → r x = 0 → Tip G l r x → Freedom G l r 0 x)
    (hp : Shading G l 0 p) (A : Finset V) :
    ∃ q, OutsideShade G l r 0 q ∧
      ∀ x ∈ A, Mark l r x → r x = 0 → CoverAt G l r 0 q x :=
  process_given (fun _ => h.left_middle geo hp) free hp A

theorem Wires.process (hp : Shading G l 0 p) (A : Finset V) :
    ∃ q, OutsideShade G l r 0 q ∧
      ∀ x ∈ A, Mark l r x → r x = 0 → CoverAt G l r 0 q x :=
  h.process_with geo (fun _ => h.free_left geo disks best) hp A

end
end FourColor.HexTurn
