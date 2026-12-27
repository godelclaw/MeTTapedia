import MettapediaFourColor.LocalPortMomentClass

/-!
# Writing the final names on an arbitrary erased set
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

open Port Port.Dual

/-- The isolated-site argument for a punctured wheel extends to every erased set. -/
theorem fill_erased {V : Type} [Finite V] {G : SimpleGraph V} {I : V → Prop} {p q : V → Ink}
    (same : ∀ v, ¬I v → q v = p v) :
    Vertex.Route (Moment.erase G I) p q := by
  classical
  suffices ∀ s : Finset V, (∀ v ∉ s, q v = p v) →
      Vertex.Route (Moment.erase G I) p q by
    let _ := Fintype.ofFinite V
    exact this Finset.univ (by simp)
  intro s
  induction s using Finset.induction_on generalizing q with
  | empty =>
    intro h
    rw [show q = p from funext (fun v => h v (by simp))]
    exact .refl
  | @insert v s hv ih =>
    intro h
    by_cases b : I v
    · have r : Vertex.Route (Moment.erase G I) p (Function.update q v (p v)) := by
        apply ih
        · intro i e
          rw [Function.update_of_ne (show i ≠ v from fun a => e (a.symm ▸ b)),same _ e]
        intro i e
        by_cases eq : i = v
        · simp [eq]
        rw [Function.update_of_ne eq,h _ (by simp [e,eq])]
      have t := Moment.isolated (G := G) (I := I) b
        (Function.update q v (p v)) (q v)
      rw [Function.update_idem,Function.update_eq_self] at t
      exact r.trans t
    apply ih same
    intro i e
    by_cases eq : i = v
    · exact eq.symm ▸ same v b
    exact h _ (by simp [e,eq])

end
end FourColor.Augment.Local.Straight.Surround
