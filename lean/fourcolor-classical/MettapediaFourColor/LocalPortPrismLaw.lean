import MettapediaFourColor.LocalPortPrismStack

/-!
# An exact cancellation criterion for arbitrary marked vertices

A constant marked XOR on an entire class is equivalent to adjacent
pair cancellation in every reading. A single word failing this test
supplies a change of XOR in at most two rounds, starting from that
very field. There is no bound here on components per round.
-/
namespace FourColor.Augment.Local.Port.Dual.Prism
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {n : ℕ} [NeZero n]
  {z : Fin n → W} {i j b c d e f : Fin n} {a : Ink}
variable {t : Fin n → Bool}

theorem shift_sum (l : List Ink) (k : Ink) :
    (l.map (· + k)).sum = l.sum + if l.length % 2 = 0 then 0 else k := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.sum_cons,List.length_cons]
    by_cases h : l.length % 2 = 0
    · rw [ite_eq_left h,ite_eq_right (by omega : (l.length+1)%2 ≠ 0)]
      exact (show ∀ x y k : Ink, x+k+(y+0) = x+y+k by decide +kernel) _ _ _
    rw [ite_eq_right h,ite_eq_left (by omega : (l.length+1)%2 = 0)]
    exact (show ∀ x y k : Ink, x+k+(y+k) = x+y+0 by decide +kernel) _ _ _

theorem Delete.sum_eq {l r : List Ink} (h : Delete l r) : l.sum = r.sum := by
  induction h with
  | empty => rfl
  | keep _ _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | pop _ ih =>
    rw [List.sum_cons,ih,List.sum_cons]
    exact (show ∀ x y : Ink, x+(x+y) = y by decide +kernel) _ _

def Unchanged (H : SimpleGraph W) (z : Fin n → W) (p : W → Ink) (t : Fin n → Bool) :=
  ∀ q, Rounds H 2 p q → (labels t (q ∘ z)).sum = (labels t (p ∘ z)).sum

variable [Finite W]

theorem Unchanged.even (h : Unchanged H z p t) (ok : Vertex.Proper H p) :
    (labels t (p ∘ z)).length % 2 = 0 := by
  have flat : Flat H p axis (fun _ => 1) := fun _ _ _ _ => rfl
  have nz : axis ≠ 0 := by decide +kernel
  let q := paint p axis (fun _ => 1)
  have path : Rounds H 2 p q := .step nz (flat.run ok nz) .stay
  have read : labels t (q ∘ z) = (labels t (p ∘ z)).map (· + axis) := by
    simp [q,labels,flagged,List.map_map,Function.comp_def,reel,paint]
  have eq := h _ path
  rw [read,shift_sum,add_eq_left] at eq
  by_contra bad
  rw [ite_eq_right bad] at eq
  exact nz eq

theorem Unchanged.fixed (h : Unchanged H z p t) (ok : Vertex.Proper H p) :
    Fixed H z p (lanes t) 2 := by
  intro q path
  have first := h.even ok
  have last : (labels t (q ∘ z)).length % 2 = 0 := by
    simpa only [labels,flagged,List.length_map] using first
  rw [selected_sum t z q last,selected_sum t z p first,h q path]

theorem Unchanged.cancel (h : Unchanged H z p t) (disk : PlanarCuts H z)
    (ok : Vertex.Proper H p) : Delete (labels t (p ∘ z)) [] := by
  have result := (h.fixed ok).lift disk ok stackOp
  rw [selected stackOp (fun _ => rfl) t _ (h.even ok)] at result
  apply (stack_iff _).mp
  rw [← read_stack,result]
  rfl

theorem marks_escape (disk : PlanarCuts H z) (ok : Vertex.Proper H p)
    (bad : stack (labels t (p ∘ z)) ≠ []) :
    ∃ q, Rounds H 2 p q ∧ Vertex.Proper H q ∧
      (labels t (q ∘ z)).sum ≠ (labels t (p ∘ z)).sum := by
  by_contra! no
  have h : Unchanged H z p t :=
    fun q path => no _ path (Vertex.route_proper ok path.route)
  exact bad ((stack_iff _).mpr (h.cancel disk ok))

theorem class_iff (disk : PlanarCuts H z) (ok : Vertex.Proper H p) (t : Fin n → Bool) :
    (∀ q, Vertex.Route H p q → (labels t (q ∘ z)).sum = (labels t (p ∘ z)).sum) ↔
    (∀ q, Vertex.Route H p q → Delete (labels t (q ∘ z)) []) := by
  constructor
  · intro steady q path
    have h : Unchanged H z q t :=
      fun r more => (steady _ (path.trans more.route)).trans (steady _ path).symm
    exact h.cancel disk (Vertex.route_proper ok path)
  intro cancel q path
  exact (cancel q path).sum_eq.trans (cancel p .refl).sum_eq.symm

end
end FourColor.Augment.Local.Port.Dual.Prism
