import MettapediaFourColor.CoreCliqueShore
import MettapediaFourColor.NativeTriangleInteriorCurvature
import MettapediaFourColor.NativeTriangularMinimum

/-!
# Actual triangle caps in a sphere with one exceptional vertex

A proper clique split through the marked core retains every interior
degree. When all other source degrees are five or six, each induced shore
has at least six vertices, minimum degree three, and at least five interior
pentagons. The shore maps and rotations are the literal induced maps.
-/
namespace FourColor.CoreTriangleCapGeometry

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere CliqueSeparatorColouring

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

abbrev cap {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (rotation : SimpleGraphDartRotation.Data G) (s : Finset V)
    (outer : (G.induce (s : Set V)).Dart) :
    RotationSystem ↥(s : Set V) (G.induce (s : Set V)).edgeSet :=
  (InducedSphericalRotation.data G rotation s outer).toRotationSystem

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  (rotation : SimpleGraphDartRotation.Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  {left right : Finset V} (split : Split G Finset.univ left right)
  (core a b : V) (shared : left ∩ right = {core,a,b})

def seamVertex (v : V) (member : v ∈ ({core,a,b} : Finset V)) : ↥(left : Set V) :=
  ⟨v,(Finset.mem_inter.mp (shared.symm ▸ member)).1⟩

local notation "C" => seamVertex core a b shared core (by simp)
local notation "A" => seamVertex core a b shared a (by simp)
local notation "B" => seamVertex core a b shared b (by simp)
local notation "H" => G.induce (left : Set V)

omit [Fintype V] in
theorem exclusive (v : ↥(left : Set V))
    (notCore : v ≠ C) (notA : v ≠ A) (notB : v ≠ B) : v.val ∉ right := by
  intro other
  have seam : v.val ∈ ({core,a,b} : Finset V) := shared ▸ Finset.mem_inter.mpr ⟨v.2,other⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at seam
  rcases seam with h | h | h
  · exact notCore (Subtype.ext h)
  · exact notA (Subtype.ext h)
  · exact notB (Subtype.ext h)

omit [DecidableEq V] in
theorem degree_le (v : ↥(left : Set V)) : (H).degree v ≤ G.degree v.val := by
  rw [← SimpleGraph.card_neighborSet_eq_degree,← SimpleGraph.card_neighborSet_eq_degree]
  apply Fintype.card_le_of_injective (fun w : (H).neighborSet v =>
    (⟨w.val.val,w.property⟩ : G.neighborSet v.val))
  intro u w same
  exact Subtype.ext (Subtype.ext (congrArg (fun z : G.neighborSet v.val => z.val) same))

include split shared in
theorem large (degrees : ∀ v, v ≠ core → G.degree v = 5 ∨ G.degree v = 6) :
    4 < Fintype.card ↥(left : Set V) := by
  obtain ⟨v,inside,outside⟩ := SphericalCliqueSeparators.exclusive_left G split
  have coreRight : core ∈ right :=
    (Finset.mem_inter.mp (shared.symm ▸ (by simp : core ∈ ({core,a,b} : Finset V)))).2
  have away : v ≠ core := fun same => outside (same.symm ▸ coreRight)
  let w : ↥(left : Set V) := ⟨v,inside⟩
  have preserved : (H).degree w = G.degree v :=
    ((H).degree_instance_independent w _ _).trans
      ((CoreCliqueShore.degree G split w outside).trans
        (G.degree_instance_independent v _ _))
  have lower : 5 ≤ (H).degree w := by
    rw [preserved]
    rcases degrees v away with h | h <;> omega
  have upper := (H).degree_lt_card_verts w
  omega

variable (outer : (G.induce (left : Set V)).Dart)
local notation "S" => cap G rotation left outer

theorem simple : NativeSimpleCore.Simple (cap G rotation left outer) := by
  intro d e source target
  exact SimpleGraph.Dart.ext _ _ (Prod.ext source target)

include sphere split in
theorem geometry : Geometry (cap G rotation left outer) := by
  have triangle := SphericalCliqueSeparators.triangle G rotation sphere split
  let otherOuter := Classical.choice (SphericalCliqueSeparators.shore_dart G
    (CliqueShoreGeometry.reverse_split G split)
    (SphericalTriangleCuts.two_neighbours G rotation sphere))
  exact EulerianSphere.ofSimple _
    (SphericalTriangleCuts.shore_spheres G rotation sphere split triangle outer otherOuter).1

theorem native_degree (v : ↥(left : Set V)) :
    degree (cap G rotation left outer) v = (H).degree v :=
  EulerianSimpleColouring.degree H (InducedSphericalRotation.data G rotation left outer) v

include sphere split shared in
theorem minimum (degrees : ∀ v, v ≠ core → G.degree v = 5 ∨ G.degree v = 6) :
    ∀ v : ↥(left : Set V), 3 ≤ degree (cap G rotation left outer) v := by
  intro v
  have geo := geometry G rotation sphere split outer
  have atLeast := NativeTriangularMinimum.minimum_two (S) geo v
  by_contra absent
  have two : degree (S) v = 2 := by omega
  obtain ⟨d,source⟩ := EulerianSphere.vertex_surjective (S) geo v
  have bound := NativeTriangleInteriorCurvature.two_is_small (S) geo
    (simple G rotation outer) d (by rw [source]; exact two)
  have below := large G split core a b shared degrees
  omega

include split in
theorem interior_degrees
    (degrees : ∀ v, v ≠ core → G.degree v = 5 ∨ G.degree v = 6) :
    ∀ v : ↥(left : Set V), v ≠ C → v ≠ A → v ≠ B →
      degree (cap G rotation left outer) v = 5 ∨ degree (cap G rotation left outer) v = 6 := by
  intro v notCore notA notB
  rw [native_degree,CoreCliqueShore.degree G split v
    (exclusive core a b shared v notCore notA notB)]
  exact degrees v.val (fun same => notCore (Subtype.ext same))

include split in
theorem boundary_edges (notA : core ≠ a) (notB : core ≠ b) (different : a ≠ b) :
    (rotationPrimalGraph (cap G rotation left outer)).Adj C A ∧
      (rotationPrimalGraph (cap G rotation left outer)).Adj C B ∧
      (rotationPrimalGraph (cap G rotation left outer)).Adj A B := by
  rw [EulerianSimpleColouring.primal]
  have member (v : V) (hv : v ∈ ({core,a,b} : Finset V)) : v ∈ left ∩ right := shared.symm ▸ hv
  exact ⟨split.clique (member core (by simp)) (member a (by simp)) notA,
    split.clique (member core (by simp)) (member b (by simp)) notB,
    split.clique (member a (by simp)) (member b (by simp)) different⟩

include sphere split in
theorem five_inside (notA : core ≠ a) (notB : core ≠ b) (different : a ≠ b)
    (degrees : ∀ v, v ≠ core → G.degree v = 5 ∨ G.degree v = 6) :
    5 ≤ (NativeTriangleInteriorCurvature.interiorFives (cap G rotation left outer) C A B).card := by
  obtain ⟨ca,cb,ab⟩ := boundary_edges G rotation split core a b shared outer notA notB different
  exact NativeTriangleInteriorCurvature.five_inside (S) (geometry G rotation sphere split outer)
    (simple G rotation outer) (large G split core a b shared degrees)
    (minimum G rotation sphere split core a b shared outer degrees) C A B ca cb ab
    (interior_degrees G rotation split core a b shared outer degrees)

end
end FourColor.CoreTriangleCapGeometry
