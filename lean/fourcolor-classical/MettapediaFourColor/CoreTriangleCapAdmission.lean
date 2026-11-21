import MettapediaFourColor.CoreTriangleJointBudget
import MettapediaFourColor.TriangleShoreDegree

/-!
# A two-pentagon core seam supplies actual admitted smaller caps

The source has one exceptional core and otherwise degrees five or six.
Both other seam vertices have degree five. Each loses at least one
neighbour on either proper shore, so it supplies a low core neighbour
in each cap. The actual split also supplies minimum degree, unchanged
remote degrees, the joint odd budget, and strict actual dart descent.
-/
namespace FourColor.CoreTriangleCapAdmission

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere CliqueSeparatorColouring
open CoreTriangleCapGeometry

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  (rotation : SimpleGraphDartRotation.Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  {left right : Finset V} (split : Split G Finset.univ left right)
  (core a b : V) (shared : left ∩ right = {core,a,b})
  (outer : (G.induce (left : Set V)).Dart)

local notation "S" => cap G rotation left outer
local notation "C" => seamVertex core a b shared core (by simp)
local notation "A" => seamVertex core a b shared a (by simp)
local notation "B" => seamVertex core a b shared b (by simp)

theorem upper (degrees : ∀ v, v ≠ core → G.degree v = 5 ∨ G.degree v = 6) :
    ∀ v, v ≠ C → degree (cap G rotation left outer) v ≤ 6 := by
  intro v away
  rw [native_degree G rotation outer v]
  have bound := CoreTriangleCapGeometry.degree_le G v
  have notCore : v.val ≠ core := fun same => away (Subtype.ext same)
  rcases degrees v.val notCore with five | six <;> omega

include split in
theorem remote (degrees : ∀ v, v ≠ core → G.degree v = 5 ∨ G.degree v = 6) :
    ∀ v, v ≠ C → ¬ (rotationPrimalGraph (cap G rotation left outer)).Adj C v →
      5 ≤ degree (cap G rotation left outer) v := by
  intro v away far
  have member : core ∈ left ∩ right := shared.symm ▸ (by simp : core ∈ ({core,a,b} : Finset V))
  have near (v : V) (hv : v ∈ left ∩ right) (different : v ≠ core) : G.Adj core v :=
    split.clique member hv different.symm
  have lower (v : V) (different : v ≠ core) (_far : ¬ G.Adj core v) : 5 ≤ G.degree v := by
    rcases degrees v different with five | six <;> omega
  have result := CoreCliqueShore.remote_minimum G split core member near lower v away
    (by simpa only [EulerianSimpleColouring.primal,seamVertex,CoreCliqueShore.coreVertex] using far)
  rw [native_degree G rotation outer v]
  exact result

include sphere split in
theorem seam_low
    (degrees : ∀ v, v ≠ core → G.degree v = 5 ∨ G.degree v = 6)
    (aFive : G.degree a = 5) : degree (cap G rotation left outer) A ≤ 4 := by
  have member : a ∈ left ∩ right := shared.symm ▸ (by simp : a ∈ ({core,a,b} : Finset V))
  let reversed := CliqueShoreGeometry.reverse_split G split
  have reverseShared : right ∩ left = {core,a,b} := (Finset.inter_comm right left).trans shared
  let otherOuter := Classical.choice (SphericalCliqueSeparators.shore_dart G reversed
    (SphericalTriangleCuts.two_neighbours G rotation sphere))
  let otherA := seamVertex core a b reverseShared a (by simp)
  have lower := minimum G rotation sphere reversed core a b reverseShared otherOuter degrees otherA
  have sum := TriangleShoreDegree.seam_degree G split
    (SphericalCliqueSeparators.triangle G rotation sphere split) a member
  have first := native_degree G rotation outer A
  have second := native_degree G rotation otherOuter otherA
  rw [aFive] at sum
  change (G.induce (left : Set V)).degree A +
    (G.induce (right : Set V)).degree otherA = 7 at sum
  omega

include sphere split in
theorem low (notA : core ≠ a) (notB : core ≠ b) (different : a ≠ b)
    (degrees : ∀ v, v ≠ core → G.degree v = 5 ∨ G.degree v = 6)
    (aFive : G.degree a = 5) :
    ∃ v, (rotationPrimalGraph (cap G rotation left outer)).Adj C v ∧
      degree (cap G rotation left outer) v ≤ 4 :=
  ⟨A,(boundary_edges G rotation split core a b shared outer notA notB different).1,
    seam_low G rotation sphere split core a b shared outer degrees aFive⟩

include sphere split in
theorem strict_darts : Nat.card (cap G rotation left outer).D < Nat.card G.Dart := by
  have incident (v : V) : ∃ w, G.Adj v w := by
    obtain ⟨w,_,edge,_,_⟩ := SphericalTriangleCuts.two_neighbours G rotation sphere v
    exact ⟨w,edge⟩
  have nativeDarts : Nat.card (cap G rotation left outer).D =
      Nat.card (G.induce (left : Set V)).Dart := Nat.card_congr (Equiv.refl _)
  rw [nativeDarts,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact CliqueShoreGeometry.strict_darts G left (by simpa using split.left_strict) incident

include sphere split in
theorem supplied (notA : core ≠ a) (notB : core ≠ b) (different : a ≠ b)
    (degrees : ∀ v, v ≠ core → G.degree v = 5 ∨ G.degree v = 6)
    (aFive : G.degree a = 5) (bFive : G.degree b = 5)
    (budget : (NativeCoreParity.oddOutside rotation.toRotationSystem core).card ≤ 17) :
    Geometry (cap G rotation left outer) ∧
      (∀ v, 3 ≤ degree (cap G rotation left outer) v) ∧
      (∀ v, v ≠ C → degree (cap G rotation left outer) v ≤ 6) ∧
      (∀ v, v ≠ C → ¬ (rotationPrimalGraph (cap G rotation left outer)).Adj C v →
        5 ≤ degree (cap G rotation left outer) v) ∧
      (NativeCoreParity.oddOutside (cap G rotation left outer) C).card ≤ 12 ∧
      (∃ v, (rotationPrimalGraph (cap G rotation left outer)).Adj C v ∧
        degree (cap G rotation left outer) v ≤ 4) ∧
      Nat.card (cap G rotation left outer).D < Nat.card G.Dart :=
  ⟨geometry G rotation sphere split outer,
    minimum G rotation sphere split core a b shared outer degrees,
    upper G rotation core a b shared outer degrees,
    remote G rotation split core a b shared outer degrees,
    CoreTriangleJointBudget.cap_budget G rotation split core a b shared outer sphere
      notA notB different degrees aFive bFive budget,
    low G rotation sphere split core a b shared outer notA notB different degrees aFive,
    strict_darts G rotation sphere split outer⟩

end
end FourColor.CoreTriangleCapAdmission
