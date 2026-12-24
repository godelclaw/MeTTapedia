import MettapediaFourColor.LocalPortRegionFive

/-!
# Advancing around a pentagon

With one matching fixed, use the second of its two marks. Every partner
there either joins the ends or advances the pair of marks by two.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
namespace Five
variable {w : Fin 5 → V} {a b : Fin 5} {N : SimpleGraph V}

variable {m : V} {R : V → V → V}

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem of_rim (r : Rho K R) (u : Local.Rim K R i j k l m) :
    Cycle K ![i,j,k,l,m] := by
  constructor
  · intro a
    fin_cases a
    · exact u.ij
    · exact u.jk
    · exact u.kl
    · exact u.lm
    exact u.mi
  intro a
  fin_cases a
  · exact u.ik r
  · exact u.step.ik r
  · exact u.step.step.ik r
  · exact u.step.step.step.ik r
  exact u.step.step.step.step.ik r

omit [DecidableEq V] in
include g in
theorem choose (r : Cycle K w) (t : Partner K F H (w a) (w (a + 1)))
    (apart : ¬ (K \ F).Reachable (w a) (w (a+1))) :
    Active K F w a ∨ Active K F w (a+3) := by
  have b := r.edge (a+1)
  have c := r.edge (a+2)
  have d := r.edge (a+3)
  have e := r.edge (a+4)
  have u := r.skip (a+2)
  have v := r.skip (a+4)
  rw [add_assoc] at b c d u
  rw [show a+4+1 = a from (show ∀ z : Fin 5, z+4+1 = z by decide) a] at e
  rw [show a+4+2 = a+1 from (show ∀ z : Fin 5, z+4+2 = z+1 by decide) a] at v
  rcases t.rev.two_steps g (fun h => apart h.symm) (t.rev.off_arm b (r.skip a).symm).reachable
    (t.off_arm e.symm v).reachable c d u with f|f
  · exact .inl ⟨⟨H,t⟩,f⟩
  right
  unfold Active
  rw [show a+3+2 = a from (show ∀ z : Fin 5, z+3+2 = z by decide) a,
    show a+3+3 = a+1 from (show ∀ z : Fin 5, z+3+3 = z+1 by decide) a,add_assoc]
  exact ⟨f,H,t⟩

omit [DecidableEq V] in
include g in
theorem step (r : Cycle K w) (f : Active K F w a)
    (t : Partner K F H (w (a + 2)) (w (a + 3)))
    (apart : ¬ (K \ H).Reachable (w (a+2)) (w (a+3))) : Active K H w (a+2) := by
  have test : Active K H w (a+2) ∨ Active K H w (a+2+3) :=
    choose g r (a := a+2) (by rw [add_assoc]; exact t.symm) (by rw [add_assoc]; exact apart)
  apply test.resolve_right
  rw [show a+2+3 = a from (show ∀ z : Fin 5, z+2+3 = z by decide) a]
  intro v
  exact (t.off_other f.occupies.1 (r.skip a)
    (by have u := (r.skip (a+3)).symm
        rw [show a+3+2 = a from (show ∀ z : Fin 5, z+3+2 = z by decide) a] at u
        exact u)).2 v.occupies.1

variable {z : V → F2} {U : Finset V}

omit [DecidableEq V] in
include g in
theorem advance (r : Cycle K w) (state : Residual K R z U) (f : Active K F w a) :
    ∃ H, Partner K F H (w (a+2)) (w (a+3)) ∧ Active K H w (a+2) := by
  obtain ⟨H,t⟩ := f.2
  exact ⟨H,t,step g r f t (state.sites t.symm).1⟩

omit [DecidableEq V] in
include g in
theorem supply (r : Cycle K w) (state : Residual K R z U) (a : Fin 5) :
    ∃ F, Active K F w a := by
  obtain ⟨F,H,t⟩ := state.singles _ _ (r.edge a)
  rcases choose g r t (state.sites t).1 with u|u
  · exact ⟨F,u⟩
  obtain ⟨N,_,h⟩ := advance g r state u
  rw [show a+3+2 = a from (show ∀ z : Fin 5, z+3+2 = z by decide) a] at h
  exact ⟨N,h⟩

end Five

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
