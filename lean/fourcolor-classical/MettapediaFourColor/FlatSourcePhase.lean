import MettapediaFourColor.FlatSourceLoop
import MettapediaFourColor.GraphRegionPotential

/-!
# Flat source geometry supplies a common six-direction phase

Both original shores are connected. Signed facial integration then supplies
one phase per region vertex, aligning the actual local six-dart stars along
every internal edge. No phase field is an input hypothesis.
-/
namespace FourColor.FlatSourcePhase

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation EulerianSphere

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (inside : V → Prop) (connected : (G.induce {v | inside v}).Connected)
  (outside : (G.induce {v | ¬inside v}).Connected)
  (flat : ∀ v, inside v → G.degree v = 6)

local notation "R" => rotation.toRotationSystem

include sphere connected outside in
theorem supplied : ∃ a : {v // inside v} → ZMod 6,
    ∀ (d : G.Dart) (first : inside d.fst) (last : inside d.snd),
      a ⟨d.snd,last⟩ - a ⟨d.fst,first⟩ =
        FlatSourceLoop.direction rotation sphere inside flat d := by
  apply GraphRegionPotential.exists_potential inside connected
    (FlatSourceLoop.direction rotation sphere inside flat)
  · exact FlatStarConnection.connection_reverse R (ofSimple rotation sphere) inside
      (FlatSourceLoop.native_flat rotation inside flat)
  · intro v p supported
    exact FlatSourceLoop.closed_walk rotation sphere inside outside flat p supported

include sphere connected outside in
theorem aligned : ∃ a : {v // inside v} → ZMod 6,
    ∀ (d : G.Dart) (first : inside d.fst) (last : inside d.snd),
      FlatStarConnection.phase R (ofSimple rotation sphere) inside
          (FlatSourceLoop.native_flat rotation inside flat) d.symm + a ⟨d.snd,last⟩ =
        FlatStarConnection.phase R (ofSimple rotation sphere) inside
          (FlatSourceLoop.native_flat rotation inside flat) d + a ⟨d.fst,first⟩ + 3 := by
  obtain ⟨a,derivative⟩ := supplied rotation sphere inside connected outside flat
  refine ⟨a,?_⟩
  intro d first last
  have same := derivative d first last
  change a ⟨d.snd,last⟩ - a ⟨d.fst,first⟩ =
    FlatStarConnection.phase R (ofSimple rotation sphere) inside
        (FlatSourceLoop.native_flat rotation inside flat) d + 3 -
      FlatStarConnection.phase R (ofSimple rotation sphere) inside
        (FlatSourceLoop.native_flat rotation inside flat) d.symm at same
  linear_combination same

end
end FourColor.FlatSourcePhase
