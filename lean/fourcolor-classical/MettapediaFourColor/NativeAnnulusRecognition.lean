import MettapediaFourColor.InducedAnnularCaps
import MettapediaFourColor.InducedAnnulusBudget

/-!
# Native cut geometry supplies both disk caps

The input reads an actual induced cut: two cyclic boundary circuits,
triangular returns elsewhere, six-valent removed vertices and the exact
two lost neighbours at each boundary vertex. Spherical Euler supplies
separation. Both connected disk geometries, their complete ordered seams
and the partition of every retained edge are conclusions.

This criterion does not assert that arbitrary chart growth supplies such
a cut. That occurrence-supply obligation remains separate.
-/
namespace FourColor.NativeAnnulusRecognition
open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation GoertzelV24FaceOrbitIncidence

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  (G : SimpleGraph V) (rotation : Data G)

open scoped Classical in
structure Reading where
  keep : Finset V
  hole : V
  removed : hole ∉ keep
  outer : (G.induce (keep : Set V)).Dart
  step : Perm I
  root : I
  border : Bool → I → (G.induce (keep : Set V)).Dart
  vertices : Function.Injective (fun p : Bool × I => (border p.1 p.2).fst)
  cyclic : ∀ i j, step.SameCycle i j
  advance : ∀ side i,
    (InducedSphericalRotation.data G rotation keep outer).toRotationSystem.phi (border side i) =
      border side (step i)
  returns : ∀ d : (G.induce (keep : Set V)).Dart, (∀ side i, d ≠ border side i) →
    (InducedSphericalRotation.data G rotation keep outer).toRotationSystem.phi
      ((InducedSphericalRotation.data G rotation keep outer).toRotationSystem.phi
        ((InducedSphericalRotation.data G rotation keep outer).toRotationSystem.phi d)) = d
  degrees : ∀ v : ↥keep, G.degree v.val = (G.induce (keep : Set V)).degree v+
    if ∃ side i, (border side i).fst = v then 2 else 0
  removed_six : ∀ v, v ∉ keep → G.degree v = 6

namespace Reading
variable {G rotation} (r : Reading (I := I) G rotation)

def ports : Bool × I ↪ ↥r.keep :=
  ⟨fun p => (r.border p.1 p.2).fst,r.vertices⟩

theorem boundary_iff (v : ↥r.keep) : v ∈ InducedAnnulusBudget.boundary r.keep r.ports ↔
    ∃ side i, (r.border side i).fst = v := by
  simp only [InducedAnnulusBudget.boundary,Finset.mem_image,Finset.mem_univ,true_and]
  exact ⟨fun ⟨⟨side,i⟩,h⟩ => ⟨side,i,h⟩,fun ⟨side,i,h⟩ => ⟨(side,i),h⟩⟩

theorem degrees_budget (v : ↥r.keep) :
    G.degree v.val = (G.induce (r.keep : Set V)).degree v+
      if v ∈ InducedAnnulusBudget.boundary r.keep r.ports then 2 else 0 := by
  classical
  simpa only [r.boundary_iff] using r.degrees v

theorem budget (sphere : SphericalSixStarSupply.Sphere G rotation) :
    Fintype.card (G.induce (r.keep : Set V)).Dart+4*Fintype.card I+12 =
      6*Fintype.card ↥r.keep :=
  InducedAnnulusBudget.budget G r.keep r.ports r.degrees_budget rotation sphere r.removed_six

theorem disconnected (sphere : SphericalSixStarSupply.Sphere G rotation) :
    ¬ (G.induce (r.keep : Set V)).Connected :=
  InducedAnnulusSeparation.not_connected G rotation r.keep r.outer r.step r.root r.border
    (fun _ _ h => r.vertices (congrArg (fun d : (G.induce (r.keep : Set V)).Dart => d.fst) h))
    r.cyclic r.advance r.returns sphere (r.budget sphere)

theorem frontier (v : V) (member : v ∈ r.keep) (w : V) (outside : w ∉ r.keep)
    (edge : G.Adj v w) : ∃ side i, (r.border side i).fst.val = v := by
  have onBoundary := InducedAnnulusBudget.frontier G r.keep r.ports r.degrees_budget
    ⟨v,member⟩ w outside edge
  obtain ⟨side,i,same⟩ := (r.boundary_iff ⟨v,member⟩).mp onBoundary
  exact ⟨side,i,congrArg Subtype.val same⟩

theorem separated (sphere : SphericalSixStarSupply.Sphere G rotation) :
    ¬ (G.induce (r.keep : Set V)).Reachable
      (r.border false r.root).fst (r.border true r.root).fst :=
  InducedAnnulusSeparation.roots_separated G rotation r.keep r.outer r.step r.root r.border
    r.cyclic r.advance r.hole r.removed r.frontier sphere.connected (r.disconnected sphere)

abbrev region (side : Bool) := InducedAnnularCaps.region G r.keep r.root r.border side
abbrev data (side : Bool) := InducedAnnularCaps.capData G rotation r.keep r.outer
  r.step r.root r.border r.cyclic r.advance side

theorem minimum (low : ∀ v, 4 ≤ G.degree v) (v : ↥r.keep) :
    2 ≤ (G.induce (r.keep : Set V)).degree v := by
  have original := low v.val
  have count := r.degrees v
  split_ifs at count <;> omega

def cap (sphere : SphericalSixStarSupply.Sphere G rotation)
    (low : ∀ v, 4 ≤ G.degree v) (side : Bool) :
    IndexedTriangularDisk.Cap (r.data side).toRotationSystem r.step.symm :=
  InducedAnnularCaps.cap G rotation r.keep r.outer r.step r.root r.border r.cyclic r.advance
    r.vertices (r.separated sphere) r.returns sphere (r.minimum low) side

theorem retained_covered (sphere : SphericalSixStarSupply.Sphere G rotation)
    (v : V) (member : v ∈ r.keep) : ∃ side, v ∈ r.region side := by
  obtain ⟨side,path⟩ := InducedAnnulusSeparation.every_vertex_reaches_ring G rotation r.keep
    r.outer r.step r.root r.border r.cyclic r.advance r.hole r.removed r.frontier
    sphere.connected ⟨v,member⟩
  exact ⟨side,(InducedComponentRegion.member_iff G r.keep (r.border side r.root).fst v).mpr
    ⟨member,path⟩⟩

theorem regions_disjoint (sphere : SphericalSixStarSupply.Sphere G rotation) :
    Disjoint (r.region false) (r.region true) := by
  apply Finset.disjoint_left.mpr
  intro v first last
  obtain ⟨_,a⟩ := (InducedComponentRegion.member_iff G r.keep (r.border false r.root).fst v).mp first
  obtain ⟨_,b⟩ := (InducedComponentRegion.member_iff G r.keep (r.border true r.root).fst v).mp last
  exact r.separated sphere (a.symm.trans b)

theorem retained_edges (sphere : SphericalSixStarSupply.Sphere G rotation)
    (v w : V) (first : v ∈ r.keep) (last : w ∈ r.keep) (edge : G.Adj v w) :
    ∃ side, v ∈ r.region side ∧ w ∈ r.region side := by
  obtain ⟨side,member⟩ := r.retained_covered sphere v first
  exact ⟨side,member,InducedComponentRegion.closed G r.keep (r.border side r.root).fst
    v member w last edge⟩

end Reading
end
end FourColor.NativeAnnulusRecognition
