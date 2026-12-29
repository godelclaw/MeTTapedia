import MettapediaFourColor.LocalPortCubeLinked

/-!
# One actual switch when either opposite link is absent
-/
namespace FourColor.Augment.Local.Port.Vertex.Cube
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}

open Vertex.Exchange.Star.Double

private theorem spot (word : p ∘ z = doubleWord) {a : Ink} {i j : Fin 6}
    (other : ¬ (chains H p a).Reachable (z i) (z j))
    (distinct : ∀ k, k ≠ i → k ≠ j → doubleWord k ≠ doubleWord i ∧
      doubleWord k ≠ doubleWord i + a) :
    Vertex.flip H p a (z i) ∘ z =
      fun k => if k = i then doubleWord k + a else doubleWord k := by
  classical
  have value (k) : p (z k) = doubleWord k := congrFun word k
  funext k
  by_cases e : k = i
  · subst k
    simp only [Function.comp_apply,Vertex.flip,ite_eq_left Reachable.rfl,ite_true,value]
  have no : ¬ (chains H p a).Reachable (z i) (z k) := by
    intro path
    have d := distinct k e (fun s => other (s ▸ path))
    have live := two_colours path
    rw [value,value] at live
    exact live.elim d.1 d.2
  simp only [Function.comp_apply,Vertex.flip,ite_eq_right no,ite_eq_right e,value]

theorem direct (word : p ∘ z = doubleWord) (missing : ¬ Linked H p z) :
    ∃ q, Vertex.Step H p q ∧ Chamber.Fill (q ∘ z) := by
  by_cases e : (chains H p (ink 1)).Reachable (z 2) (z 5)
  · have no := fun f => missing ⟨e,f⟩
    refine ⟨_,⟨ink 2,by decide +kernel,z 1,rfl⟩,?_⟩
    rw [spot word no (by decide +kernel)]
    exact ⟨ink 1,ink 3,by decide +kernel⟩
  refine ⟨_,⟨ink 1,by decide +kernel,z 2,rfl⟩,?_⟩
  rw [spot word e (by decide +kernel)]
  exact ⟨ink 2,ink 3,by decide +kernel⟩

/-- A single two-colour exchange has only two possible vertex
discrepancies, so each triangle has an unchanged edge. -/
theorem step_small (step : Vertex.Step H p q) : ¬ Turns H p q := by
  obtain ⟨a,_,r,rfl⟩ := step
  let v := Vertex.flip H p a r
  have binary (i) : diff p v i = 0 ∨ diff p v i = a := by
    unfold diff v Vertex.flip
    split
    · exact .inr ((show ∀ x y : Ink, x+(x+y)=y by decide +kernel) _ _)
    · exact .inl ((show ∀ x : Ink, x+x=0 by decide +kernel) _)
  rintro ⟨i,j,k,_,_,_,x,y,t⟩
  have u := mt diff_eq.mp x
  have b := mt diff_eq.mp y
  have c := mt diff_eq.mp t
  change diff p v i ≠ diff p v j at u
  change diff p v j ≠ diff p v k at b
  change diff p v k ≠ diff p v i at c
  rcases binary i with h|h <;> rcases binary j with l|l <;> rcases binary k with m|m <;> grind

/-- This classification quantifies over arbitrary destination colourings. -/
theorem criterion (disk : Contour.Integrates H) (ring : Rim H z)
    (ok : Vertex.Proper H p) (word : p ∘ z = doubleWord) :
    (¬ Linked H p z) ↔
      ∃ q, Vertex.Proper H q ∧ Chamber.Fill (q ∘ z) ∧ ¬ Turns H p q := by
  constructor
  · intro no
    obtain ⟨q,h,f⟩ := direct word no
    refine ⟨q,?_,f,step_small h⟩
    obtain ⟨a,_,r,rfl⟩ := h
    exact Vertex.flip_proper ok
  rintro ⟨q,d,f,small⟩ both
  exact small (turns disk ring ok word both d f)

end
end FourColor.Augment.Local.Port.Vertex.Cube
