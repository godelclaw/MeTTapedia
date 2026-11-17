import MettapediaFourColor.OddBipyramidReduction
import MettapediaFourColor.NativeCoreParity

/-!
# Native folds with three-valent vertices present

The triangular bipyramid has three-valent poles. A four-valent rim star
folds those poles together, supplies an Eulerian smaller sphere, and
reconstructs every complete smaller four-colouring. This is a concrete
consumer of the minimum-three guard; no minimum-four proof is available.
The same construction covers every cyclic bipyramid of rim size at least
three. The bipyramid colouring theorem is classical mathematics.
-/
namespace FourColor.MinimumThreeFoldConsumers

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere BipyramidDarts

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] [DecidableEq I] (c : Equiv.Perm I)
  (root : I) (noFixed : ∀ i, c i ≠ i)

theorem minimum (size : 3 ≤ Fintype.card I) :
    ∀ v, 3 ≤ degree (system c root noFixed) v := by
  rintro (i | pole)
  · rw [degree_rim]
    decide
  · cases pole
    · rwa [degree_north]
    · rwa [degree_south]

theorem four_colourable (rim : ∀ i j, c.SameCycle i j)
    (size : 3 ≤ Fintype.card I) :
    (rotationPrimalGraph (system c root noFixed)).Colorable 4 :=
  ParityPairReduction.four_colourable _ (OddBipyramidReduction.hubDart c root noFixed root)
    (BipyramidDarts.geometry c root noFixed rim) (degree_rim c root noFixed root)
    (minimum c root noFixed size) (OddBipyramidReduction.legal c root noFixed root)
    (OddBipyramidReduction.paired c root noFixed root)
    (OddBipyramidReduction.away c root noFixed root)

theorem finite_bipyramids (n : ℕ) : (FiniteBipyramid.graph n).Colorable 4 :=
  four_colourable (FiniteBipyramid.cycle n) 0 (FiniteBipyramid.no_fixed n)
    (FiniteBipyramid.cyclic n) (by simp)

theorem triangular_bipyramid :
    degree (FiniteBipyramid.system 0) (Sum.inr false) = 3 ∧
      ¬ (∀ v, 4 ≤ degree (FiniteBipyramid.system 0) v) ∧
      (FiniteBipyramid.graph 0).Colorable 4 := by
  have three : degree (FiniteBipyramid.system 0) (Sum.inr false) = 3 := by
    exact degree_north (FiniteBipyramid.cycle 0) 0 (FiniteBipyramid.no_fixed 0)
  exact ⟨three,fun all => by have bound := all (Sum.inr false); omega,
    finite_bipyramids 0⟩

end
end FourColor.MinimumThreeFoldConsumers
