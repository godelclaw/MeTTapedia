import MettapediaFourColor.LocalPortHingeWrite

/-!
# Three choices over one fixed neighbourhood

Route through the colouring in which both sides agree. Recording
the old colour makes the exchange reversible. This also supplies
a bijection for counting, including when a condition on the whole
opposite star is retained.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Hinge
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {h v u w y : W} {R : Data G}
  {p q : W → Ink} {a : Ink} {P : (W → Ink) → Prop}
local notation "H" => erase G (· = h)

theorem assign (b : Sides R h v u w) (e : Defect G h v p) (target : a ≠ p v) :
    (∃ q, Vertex.Route H p q ∧ Vertex.Proper G q) ∨
    (let r := paint G h u p (p w)
     let t := paint G h u r a
     Vertex.Route H p r ∧ Defect G h v r ∧ r u = p w ∧ Agrees G w p r ∧
     Vertex.Route H r t ∧ Defect G h v t ∧ t u = a ∧ Agrees G w p t) := by
  by_cases done : ∃ q, Vertex.Route H p q ∧ Vertex.Proper G q
  · exact .inl done
  have no : ∀ q, Vertex.Route H p q → ¬Vertex.Proper G q := fun q t ok => done ⟨q,t,ok⟩
  have diff : p w ≠ p v := (e.outside (I := (· = h)) rfl (fun _ _ => rfl))
    ⟨b.right.symm.ne,b.mid.symm.ne,b.after.symm⟩
  let r := paint G h u p (p w)
  obtain ⟨f,keep⟩ := write b (.orbit _ p) no ⟨e,.refl⟩ diff (.inr rfl)
  have rw' : r w = r u := (keep w (.inl rfl)).trans painted.symm
  have rv : r v = p v := keep v (.inr b.after.symm)
  obtain ⟨g,same⟩ := write b (.orbit _ p) no f (rv.symm ▸ target : a ≠ r v) (.inl rw')
  exact .inr ⟨legal,f.1,painted,keep,legal,g.1,painted,fun i t => (same i t).trans (keep i t)⟩

abbrev Pairing (G : SimpleGraph W) (h u : W) (x : (W → Ink) × Ink) :=
  if Vertex.Proper (erase G (· = h)) x.1 then (paint G h u x.1 x.2,x.1 u) else x

theorem swap_twice (G : SimpleGraph W) (h u : W) : Function.Involutive (Pairing G h u) := by
  rintro ⟨p,a⟩
  by_cases ok : Vertex.Proper (erase G (· = h)) p
  · have yes : Vertex.Proper (erase G (· = h)) (paint G h u p a) := Vertex.route_proper ok legal
    simp only [Pairing,ok,yes,ite_true,undo ok,painted]
  simp only [Pairing,ok,ite_false]

abbrev Dependent (G : SimpleGraph W) (w : W) (f : (W → Ink) → Ink → ℤ) :=
  ∀ ⦃p q⦄, Agrees G w p q → ∀ t, f q t = f p t

variable (b : Sides R h v u w) (st : Stable (erase G (· = h)) P)
  (no : ∀ q, P q → ¬Vertex.Proper G q)
include b st no

theorem pair_weight {f : (W → Ink) → Ink → ℤ} (locality : Dependent G w f)
    (p : W → Ink) (a : Ink) :
    (if mark P G h v p ∧ a = p w then f p (p u) else 0) =
    (let t := Pairing G h u (p,a)
     if mark P G h v t.1 ∧ t.1 u = t.1 w ∧ t.2 ≠ t.1 v then f t.1 t.2 else 0) := by
  by_cases ok : Vertex.Proper H p
  case neg =>
    have bad : ¬mark P G h v p := fun d => ok (d.1.outside rfl fun _ _ => rfl)
    simp [Pairing,ok,bad]
  let q := paint G h u p a
  rw [show Pairing G h u (p,a) = (q,p u) from ite_eq_left ok]
  by_cases l : mark P G h v p ∧ a = p w
  · have diff : a ≠ p v := l.2 ▸ ok ⟨b.right.symm.ne,b.mid.symm.ne,b.after.symm⟩
    obtain ⟨g,same⟩ := write b st no l.1 diff (.inr l.2.symm)
    have hit : q u = q w := painted.trans (l.2.trans (same w (.inl rfl)).symm)
    have avoid : p u ≠ q v := by
      rw [show q v = p v from same v (.inr b.after.symm)]
      exact ok ⟨b.left.symm.ne,b.mid.symm.ne,b.before.symm⟩
    exact (ite_eq_left l).trans ((locality same _).symm.trans (ite_eq_left ⟨g,hit,avoid⟩).symm)
  refine (ite_eq_right l).trans (ite_eq_right ?_).symm
  rintro ⟨g,hit,avoid⟩
  obtain ⟨m,same⟩ := write b st no g avoid (.inl hit.symm)
  have back : paint G h u q (p u) = p := undo ok
  rw [back] at m same
  exact l ⟨m,(same w (.inl rfl)).trans (hit.symm.trans painted) |>.symm⟩


end
end FourColor.Augment.Local.Port.Dual.Moment.Hinge
