import MettapediaFourColor.ShortBoundaryTriangle

/-!
# Walking the support of a binary cycle
-/
namespace FourColor.ShortBoundary

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open IntrinsicCliqueAtoms FourCycleDescent NativeTriangularDual
open GoertzelV24FaceBoundaryLinearAlgebra GoertzelV24OrbitFaceCycleSpaceEquality
open GoertzelV24PrimalCycleSpace

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)

local notation "R" => rotation.toRotationSystem

open SimpleCycleSupport

def trace (h : G.edgeSet → F2) : Finset (Sym2 V) :=
  (support h).map (Function.Embedding.subtype _)

omit [DecidableEq V] in
theorem trace_card (h : G.edgeSet → F2) : (trace h).card = (support h).card :=
  Finset.card_map _

omit [DecidableEq V] in
theorem on_edge (h : G.edgeSet → F2) (e : G.edgeSet) :
    e.val ∈ trace h ↔ h e ≠ 0 := by
  simp [trace,SimpleCycleSupport.support,Function.Embedding.subtype]

omit [DecidableEq V] in
theorem exists_on {h : G.edgeSet → F2} {x : Sym2 V} (hx : x ∈ trace h) :
    ∃ e : G.edgeSet, e.val = x ∧ h e ≠ 0 := by
  obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hx
  exact ⟨e,rfl,(Finset.mem_filter.mp he).2⟩

omit [DecidableEq V] in
theorem valid {h : G.edgeSet → F2} {x y : V} (hx : s(x, y) ∈ trace h) : G.Adj x y := by
  obtain ⟨e,he,_⟩ := exists_on hx
  exact show s(x, y) ∈ G.edgeSet from he ▸ e.property

theorem turn {h : G.edgeSet → F2} (cycle : h ∈ f2CycleSpace G)
    {x y : V} (hx : s(x, y) ∈ trace h) : ∃ z, s(y, z) ∈ trace h ∧ x ≠ z := by
  have flow : ∀ v, scalarVertexKirchhoffSum G h v = 0 := by
    intro v
    have zero := congrFun (LinearMap.mem_ker.mp cycle) v
    change (∑ a : G.edgeSet, (if v ∈ a.val then (1 : F2) else 0)*h a) = 0 at zero
    simpa only [scalarVertexKirchhoffSum,incidentEdgeFinset,Finset.sum_filter,
      ite_mul,one_mul,zero_mul] using zero
  let e : G.edgeSet := ⟨s(x, y),valid hx⟩
  obtain ⟨⟨a,ok⟩,ha,ne,mem⟩ :=
    other_incident h flow e ((on_edge h e).mp hx) y (by simp [e])
  have on : a ∈ trace h := Finset.mem_map.mpr ⟨_,ha,rfl⟩
  induction a using Sym2.inductionOn with
  | _ u v =>
    change y ∈ s(u,v) at mem
    rcases Sym2.mem_iff.mp mem with rfl|rfl
    · exact ⟨v,on,fun eq => ne (Subtype.ext (show s(y, v) = s(x, y) by rw [eq,Sym2.eq_swap]))⟩
    exact ⟨u,by rw [Sym2.eq_swap]; exact on,
      fun eq => ne (Subtype.ext (show s(u,y) = s(x, y) by rw [eq]))⟩

omit [Fintype V] [DecidableEq V] in
theorem binary (a : F2) (ha : a ≠ 0) : a = 1 := by
  exact (by decide : ∀ t : F2, t ≠ 0 → t = 1) a ha

omit [DecidableEq V] in
theorem trace_injective : Function.Injective (trace (G := G)) := by
  intro u v eq
  funext e
  have on := on_edge u e
  rw [eq,on_edge] at on
  by_cases z : u e = 0
  · exact z.trans (not_not.mp (mt on.mp (not_not.mpr z))).symm
  exact (binary _ z).trans (binary _ (on.mpr z)).symm

end
end FourColor.ShortBoundary
