import MettapediaFourColor.LocalPortFanBudget
import MettapediaFourColor.LocalPortFanRule
import MettapediaFourColor.LocalPortHigh

/-!
# Where a least counterexample must concentrate its pentagons

At some high vertex, count two for every neighbour other than a
five and one for every five touching another high vertex. The total
there is strictly below twelve. In particular at most five neighbours
there have degree different from five, irrespective of the degree
of the high vertex.
-/
namespace FourColor.Augment.Local.Port.Wheel.Budget
open SimpleGraph CurvatureSixStarSupply
noncomputable section
variable {V : Type} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]

def shared : Finset V := by
  classical
  exact (fives G).filter (fun x => 2 ≤ contacts G x)

def load (y : V) : ℕ := by
  classical
  exact 2 * other G y + ((shared G).filter (fun x => G.Adj y x)).card

theorem charges :
    (∑ y ∈ high G, ((load G y) - 2 * other G y)) ≤
      2 * ∑ x ∈ fives G, (contacts G x - 1) := by
  classical
  calc
    _ = ∑ x ∈ shared G, contacts G x := by
      simp only [load,Nat.add_sub_cancel_left,contacts,Finset.card_filter]
      rw [Finset.sum_comm]
    _ ≤ ∑ x ∈ shared G, 2 * (contacts G x - 1) := by
      refine Finset.sum_le_sum ?_
      intro x hx
      have : 2 ≤ contacts G x := (Finset.mem_filter.mp hx).2
      omega
    _ ≤ ∑ x ∈ fives G, 2 * (contacts G x - 1) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem select (euler : (fives G).card = 12 + negativeCurvature G)
    (need : ∀ x ∈ fives G, 1 ≤ contacts G x)
    (reserve : ∀ y ∈ high G, 2 ≤ other G y) :
    ∃ y ∈ high G, load G y ≤ 11 := by
  classical
  have book := account G euler need reserve
  have enough := charges G
  by_contra! h
  have bound : (∑ _y ∈ high G, 8) ≤
      ∑ y ∈ high G, (load G y - 2 * other G y + 2 * (other G y - 2)) := by
    refine Finset.sum_le_sum ?_
    intro y hy
    specialize h y hy
    specialize reserve y hy
    omega
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum] at bound
  unfold highCount at book
  omega

end
end FourColor.Augment.Local.Port.Wheel.Budget

namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence ReferenceEvenWheelExclusion
open MinimalExceptionalEmbedding (rotation)
open EvenWheelBoundaryReading (Index petal)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
local instance countFanEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance countFanAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance countFanN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance countFanF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _
open ReferenceCurvatureLocalization Budget

theorem required (v) (hv : v ∈ CurvatureSixStarSupply.fives (dualGraph A small pt)) :
    1 ≤ Budget.contacts (dualGraph A small pt) v := by
  obtain ⟨y,e,d⟩ := high_neighbour A small pt v (Finset.mem_filter.mp hv).2
  exact Budget.one _ _ _ e d

theorem reserve (v : OrbitFace (original A small pt).toRotationSystem) :
    2 ≤ Budget.other (dualGraph A small pt) v := by
  obtain ⟨y,z,e,f,ne,hy,hz,_⟩ := two_other A small pt v
  exact Budget.two _ _ _ _ e f ne hy hz

theorem incidence :
    12 + (∑ x ∈ CurvatureSixStarSupply.fives (dualGraph A small pt),
      (Budget.contacts (dualGraph A small pt) x - 1)) +
      (∑ y ∈ high A small pt, (Budget.other (dualGraph A small pt) y - 2)) =
        4 * highCount A small pt :=
  account _ (fives_eq A small pt) (required A small pt) (fun v _ => reserve A small pt v)

theorem concentrate :
    ∃ y ∈ high A small pt, Budget.load (dualGraph A small pt) y ≤ 11 :=
  Budget.select _ (fives_eq A small pt) (required A small pt) (fun v _ => reserve A small pt v)

end
end FourColor.Augment.Local.Port.Wheel
