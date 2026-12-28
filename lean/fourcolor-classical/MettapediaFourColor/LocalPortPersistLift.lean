import MettapediaFourColor.LocalPortPersistLoss

/-!
# Restoring a hub at the same spoke throughout one round
-/
namespace FourColor.Augment.Local.Port.Dual.Persist
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Moment.Chamber.Layer.Batch
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {W : Type} {G : SimpleGraph W} {p q r : W → Ink} {d m : Ink} {x y : W} {N : Finset W}

def put (x : W) (p : W → Ink) (m : Ink) (i : W) := if i = x then m else p i

def Ring (G : SimpleGraph W) (x : W) (N : Finset W) := ∀ i, i ∈ N ↔ G.Adj x i

theorem restore (old : Vertex.Proper (Hole G x) p)
    (fresh : ∀ i, G.Adj x i → p i ≠ m) : Vertex.Proper G (put x p m) := by
  intro i j e
  by_cases a : i = x
  · subst i
    simpa [put,e.ne.symm] using (fresh _ e).symm
  by_cases b : j = x
  · subst j
    simpa [put,e.ne] using fresh _ e.symm
  simpa [put,a,b] using old (show (Hole G x).Adj i j from ⟨e,a,b⟩)

theorem at_spoke (ring : Ring G x N) (old : Vertex.Proper (Hole G x) p)
    (s : Alone N p y) : Vertex.Proper (Spoke G x y) (put x p (p y)) := by
  apply restore
  · exact fun _ _ e => old ⟨e.1.1,e.2⟩
  exact fun i e => s i ((ring i).mpr e.1) (e.2.1 rfl)

theorem lift_round (ring : Ring G x N) (step : Round (Hole G x) p q d)
    (s : Alone N p y) (t : Alone N q y) :
    Round (Spoke G x y) (put x p (p y)) (put x q (q y)) d := by
  refine ⟨step.nz,at_spoke ring step.start s,at_spoke ring step.last t,fun i => ?_⟩
  by_cases eq : i = x
  · simpa [put,eq] using step.step y
  simpa [put,eq] using step.step i

theorem reset [Finite W] {a b : Ink} (old : Vertex.Proper G (put x p a))
    (fresh : Vertex.Proper G (put x p b)) : Vertex.Route G (put x p a) (put x p b) := by
  by_cases eq : a = b
  · rw [eq]; exact .refl
  have nz := (show ∀ a b : Ink, a ≠ b → a + b ≠ 0 by decide +kernel) _ _ eq
  apply Round.route (d := a+b)
  refine ⟨nz,old,fresh,fun i => ?_⟩
  by_cases atx : i = x
  · exact .inr (by simpa only [put,atx,ite_true] using
      (show ∀ a b : Ink, a + (a+b) = b by decide +kernel) a b)
  exact .inl (by simp [put,atx])

end
end FourColor.Augment.Local.Port.Dual.Persist
