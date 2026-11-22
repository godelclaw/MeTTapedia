import MettapediaFourColor.CoreTriangleCapAdmission
import MettapediaFourColor.NativeTriangleBoundaryOdd

/-!
# Every proper core triangle is admissible below degree eleven

All noncore source degrees are five or six. Opposite shore degrees add
to the source degree plus two. No two boundary vertices of either cap
can both have degree three. Thus one noncore boundary vertex is low,
and exact parity accounting bounds each cap's off-core odd set by twelve.
No degree-five restriction on the two noncore seam vertices is required.
-/
namespace FourColor.CoreTenTriangleCapAdmission

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere CliqueSeparatorColouring
open CoreTriangleCapGeometry NativeTriangleBoundaryOdd

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

private theorem adjusted_four (d : ℕ) (lower : 3 ≤ d) (upper : d ≤ 4) :
    d + contribution d ≤ 4 := by
  interval_cases d <;> norm_num [contribution]

private theorem adjusted_five (d : ℕ) (lower : 3 ≤ d) (upper : d ≤ 5) :
    d + contribution d ≤ 6 := by
  interval_cases d <;> norm_num [contribution]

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

include sphere split in
theorem boundary_control (notA : core ≠ a) (notB : core ≠ b) (different : a ≠ b)
    (degrees : ∀ v, v ≠ core → G.degree v = 5 ∨ G.degree v = 6)
    (coreBound : G.degree core ≤ 10) :
    (∃ v, (rotationPrimalGraph S).Adj C v ∧ degree S v ≤ 4) ∧
      degree S C + degree S A + contribution (degree S A) +
        degree S B + contribution (degree S B) ≤ 18 := by
  let reversed := CliqueShoreGeometry.reverse_split G split
  have reverseShared : right ∩ left = {core,a,b} := (Finset.inter_comm right left).trans shared
  let otherOuter := Classical.choice (SphericalCliqueSeparators.shore_dart G reversed
    (SphericalTriangleCuts.two_neighbours G rotation sphere))
  let T := cap G rotation right otherOuter
  let c := seamVertex core a b reverseShared core (by simp)
  let x := seamVertex core a b reverseShared a (by simp)
  let y := seamVertex core a b reverseShared b (by simp)
  have minimum := CoreTriangleCapGeometry.minimum G rotation sphere split core a b shared
    outer degrees
  have otherMinimum := CoreTriangleCapGeometry.minimum G rotation sphere reversed core a b
    reverseShared otherOuter degrees
  have otherLarge := CoreTriangleCapGeometry.large G reversed core a b reverseShared degrees
  have otherGeometry := CoreTriangleCapGeometry.geometry G rotation sphere reversed otherOuter
  have otherSimple := CoreTriangleCapGeometry.simple G rotation otherOuter
  have otherEdges := CoreTriangleCapGeometry.boundary_edges G rotation reversed core a b
    reverseShared otherOuter notA notB different
  have noThrees (u v : ↥(right : Set V)) (edge : (rotationPrimalGraph T).Adj u v)
      (first : degree T u = 3) : degree T v ≠ 3 := by
    intro second
    obtain ⟨d,source,target⟩ := edge
    have small := NativeTriangleInteriorCurvature.adjacent_threes_are_small T
      otherGeometry otherSimple d (by rw [source]; exact first) (by rw [target]; exact second)
    omega
  have member (v : V) (hv : v ∈ ({core,a,b} : Finset V)) : v ∈ left ∩ right := shared.symm ▸ hv
  have sumCore : degree S C + degree T c = G.degree core + 2 := by
    rw [native_degree,native_degree]
    exact TriangleShoreDegree.seam_degree G split
      (SphericalCliqueSeparators.triangle G rotation sphere split) core (member core (by simp))
  have sumA : degree S A + degree T x = G.degree a + 2 := by
    rw [native_degree,native_degree]
    exact TriangleShoreDegree.seam_degree G split
      (SphericalCliqueSeparators.triangle G rotation sphere split) a (member a (by simp))
  have sumB : degree S B + degree T y = G.degree b + 2 := by
    rw [native_degree,native_degree]
    exact TriangleShoreDegree.seam_degree G split
      (SphericalCliqueSeparators.triangle G rotation sphere split) b (member b (by simp))
  have oldA : G.degree a ≤ 6 := by rcases degrees a notA.symm with h | h <;> omega
  have oldB : G.degree b ≤ 6 := by rcases degrees b notB.symm with h | h <;> omega
  have lc : 3 ≤ degree S C := minimum C
  have la : 3 ≤ degree S A := minimum A
  have lb : 3 ≤ degree S B := minimum B
  have rc : 3 ≤ degree T c := otherMinimum c
  have ra : 3 ≤ degree T x := otherMinimum x
  have rb : 3 ≤ degree T y := otherMinimum y
  have upperCore : degree S C ≤ 9 := by omega
  have upperA : degree S A ≤ 5 := by omega
  have upperB : degree S B ≤ 5 := by omega
  have oneLow : degree S A ≤ 4 ∨ degree S B ≤ 4 := by
    by_cases first : degree S A ≤ 4
    · exact Or.inl first
    · have atX : degree T x = 3 := by omega
      have atY := noThrees x y otherEdges.2.2 atX
      exact Or.inr (by omega)
  have edges := CoreTriangleCapGeometry.boundary_edges G rotation split core a b shared outer
    notA notB different
  refine ⟨?_,?_⟩
  · rcases oneLow with h | h
    · exact ⟨A,edges.1,h⟩
    · exact ⟨B,edges.2.1,h⟩
  · by_cases below : degree S C ≤ 8
    · rcases oneLow with h | h
      · have l := adjusted_four _ la h
        have r := adjusted_five _ lb upperB
        omega
      · have l := adjusted_five _ la upperA
        have r := adjusted_four _ lb h
        omega
    · have otherCore : degree T c = 3 := by omega
      have notX := noThrees c x otherEdges.1 otherCore
      have notY := noThrees c y otherEdges.2.1 otherCore
      have aLow : degree S A ≤ 4 := by omega
      have bLow : degree S B ≤ 4 := by omega
      have l := adjusted_four _ la aLow
      have r := adjusted_four _ lb bLow
      omega

include sphere split in
theorem odd_budget (notA : core ≠ a) (notB : core ≠ b) (different : a ≠ b)
    (degrees : ∀ v, v ≠ core → G.degree v = 5 ∨ G.degree v = 6)
    (coreBound : G.degree core ≤ 10) :
    (NativeCoreParity.oddOutside S C).card ≤ 12 := by
  have boundary := boundary_control G rotation sphere split core a b shared outer
    notA notB different degrees coreBound
  have interior := interior_degrees G rotation split core a b shared outer degrees
  have count := NativeTriangleBoundaryOdd.bound S C A B interior
  have balance := NativeTriangleInteriorCurvature.exact_curvature S
    (geometry G rotation sphere split outer) C A B
    (fun same => notA (congrArg Subtype.val same))
    (fun same => notB (congrArg Subtype.val same))
    (fun same => different (congrArg Subtype.val same)) interior
  omega

include sphere split in
theorem supplied (notA : core ≠ a) (notB : core ≠ b) (different : a ≠ b)
    (degrees : ∀ v, v ≠ core → G.degree v = 5 ∨ G.degree v = 6)
    (coreBound : G.degree core ≤ 10) :
    Geometry S ∧ (∀ v, 3 ≤ degree S v) ∧
      (∀ v, v ≠ C → degree S v ≤ 6) ∧
      (∀ v, v ≠ C → ¬ (rotationPrimalGraph S).Adj C v → 5 ≤ degree S v) ∧
      (NativeCoreParity.oddOutside S C).card ≤ 12 ∧
      (∃ v, (rotationPrimalGraph S).Adj C v ∧ degree S v ≤ 4) ∧
      Nat.card (cap G rotation left outer).D < Nat.card G.Dart :=
  ⟨geometry G rotation sphere split outer,
    minimum G rotation sphere split core a b shared outer degrees,
    CoreTriangleCapAdmission.upper G rotation core a b shared outer degrees,
    CoreTriangleCapAdmission.remote G rotation split core a b shared outer degrees,
    odd_budget G rotation sphere split core a b shared outer notA notB different degrees coreBound,
    (boundary_control G rotation sphere split core a b shared outer
      notA notB different degrees coreBound).1,
    CoreTriangleCapAdmission.strict_darts G rotation sphere split outer⟩

end
end FourColor.CoreTenTriangleCapAdmission
