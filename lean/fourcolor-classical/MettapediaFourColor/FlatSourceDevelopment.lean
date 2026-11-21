import MettapediaFourColor.FlatSourceVectorForm

/-!
# Source-supplied integer triangular-lattice coordinates

Both direction and translation periods are integrated from actual source
geometry. The coordinate map may overlap; all internal directed edges
retain their true six-direction vector. No plane chart is assumed.
-/
namespace FourColor.FlatSourceDevelopment

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (inside : V → Prop)
  (connected : (G.induce {v | inside v}).Connected)
  (outside : (G.induce {v | ¬inside v}).Connected)
  (flat : ∀ v, inside v → G.degree v = 6)

include sphere connected outside in
theorem supplied : ∃ (a : {v // inside v} → ZMod 6) (point : {v // inside v} → ℤ × ℤ),
    (∀ (d : G.Dart) (first : inside d.fst) (last : inside d.snd),
      FlatSourceVectorForm.index rotation sphere inside flat a d.symm last =
        FlatSourceVectorForm.index rotation sphere inside flat a d first + 3) ∧
    ∀ (d : G.Dart) (first : inside d.fst) (last : inside d.snd),
      point ⟨d.snd,last⟩ - point ⟨d.fst,first⟩ =
        TriangularDirections.vector
          (FlatSourceVectorForm.index rotation sphere inside flat a d first) := by
  obtain ⟨a,aligned⟩ := FlatSourcePhase.aligned rotation sphere inside connected outside flat
  have reverse := FlatSourceVectorForm.reverse rotation sphere inside flat a aligned
  have periods (v : V) (p : G.Walk v v)
      (supported : ∀ u, u ∈ p.support → inside u) :
      CycleFaceStokes.integral (FlatSourceVectorForm.form rotation sphere inside flat a) p = 0 := by
    apply GraphWalkIntegral.closed_of_simple
      (FlatSourceVectorForm.form rotation sphere inside flat a) reverse inside
    · intro u q cycle support
      exact SourceClosedForm.simple_cycle rotation sphere inside outside
        (FlatSourceVectorForm.form rotation sphere inside flat a) reverse
        (FlatSourceVectorForm.closed rotation sphere inside flat a aligned) q cycle support
    · exact supported
  obtain ⟨point,derivative⟩ := GraphRegionPotential.exists_potential inside connected
    (FlatSourceVectorForm.form rotation sphere inside flat a) reverse periods
  refine ⟨a,point,aligned,?_⟩
  intro d first last
  exact (derivative d first last).trans
    (FlatSourceVectorForm.internal rotation sphere inside flat a d first last)

end
end FourColor.FlatSourceDevelopment
