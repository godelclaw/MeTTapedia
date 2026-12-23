import MettapediaFourColor.LocalPortEntryCount
import MettapediaFourColor.LocalPortTileExclusion
import MettapediaFourColor.LocalPortVia

/-!
# Fifteen actual entrances

Count distinct faces. The five-sided face comes with an incidence
to a short face and another to a large face of degree at most thirteen.
The former is where the detours take place. The latter is where
the resulting field can be read from the large face.
-/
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
local instance entryRefEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance entryRefAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance entryRefN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance entryRefF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _
open ReferenceCurvatureLocalization ReferenceSixStarSupply FourColor.Augment.Local.Port.Dual

theorem entry_count :
    15 ≤ (Budget.entries (dualGraph A small pt)).card :=
  Budget.fifteen (Native.geometry (original A small pt) (native A small pt))
    (fives_eq A small pt) (required A small pt) (fun v _ => reserve A small pt v)

theorem entry_good {x : Face (original A small pt)}
    (h : x ∈ Budget.entries (dualGraph A small pt)) :
    ShortFaces.Good (original A small pt).toRotationSystem x := by
  let G := dualGraph A small pt
  let D := original A small pt
  have five : G.degree x = 5 := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
  have size (v : Face D) : G.degree v = (rim D v).card :=
    degree_eq_face_darts A small pt v
  refine ⟨(size x).symm.trans five,?_⟩
  by_cases sees : ∃ v, G.Adj x v ∧ G.degree v = 5
  · obtain ⟨y,⟨d,l,r⟩,e⟩ := sees
    have side : (rim D (outer D d)).card = 5 := by
      rw [show outer D d = y from r,← size]
      exact e
    exact .inl ⟨d,(on_rim _).mpr l,side⟩
  have b : Budget.contacts G x ≤ 2 := (Finset.mem_filter.mp h).2.1.resolve_left sees
  right
  let low := (G.neighborFinset x).filter (fun v => ¬7 ≤ G.degree v)
  have many : 3 ≤ low.card := by
    have counts := Finset.card_filter_add_card_filter_not (s := G.neighborFinset x)
      (fun v => 7 ≤ G.degree v)
    have eq : Budget.contacts G x =
        ((G.neighborFinset x).filter (fun v => 7 ≤ G.degree v)).card := by
      unfold Budget.contacts CurvatureSixStarSupply.high
      congr 1
      ext y
      simp [SimpleGraph.adj_comm,and_comm]
    rw [G.card_neighborFinset_eq_degree,← eq,five] at counts
    change Budget.contacts G x + low.card = 5 at counts
    omega
  let six := (rim D x).filter (fun d => ShortFaces.across D.toRotationSystem d = 6)
  have sub : low ⊆ six.image (outer D) := by
    intro v hv
    obtain ⟨w,notHigh⟩ := Finset.mem_filter.mp hv
    have adj := (G.mem_neighborFinset _ _).mp w
    have nf : G.degree v ≠ 5 := fun e => sees ⟨v,adj,e⟩
    have mn : 5 ≤ G.degree v := minimum_degree A small pt v
    have eq : G.degree v = 6 := by omega
    obtain ⟨d,l,r⟩ := adj
    have side : (rim D (outer D d)).card = 6 := by
      rw [show outer D d = v from r,← size]
      exact eq
    exact Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨(on_rim _).mpr l,side⟩,r⟩
  exact many.trans ((Finset.card_le_card sub).trans Finset.card_image_le)

theorem entry_exit {x : Face (original A small pt)}
    (h : x ∈ Budget.entries (dualGraph A small pt)) :
    ∃ n, left (original A small pt) n = x ∧
      7 ≤ (rim (original A small pt) (outer (original A small pt) n)).card ∧
      (rim (original A small pt) (outer (original A small pt) n)).card ≤ 13 ∧
      Budget.score (dualGraph A small pt) (outer (original A small pt) n) ≤ 11 := by
  let G := dualGraph A small pt
  let D := original A small pt
  obtain ⟨y,hy,adj,cheap⟩ := (Finset.mem_filter.mp h).2.2
  have high : 7 ≤ G.degree y := (Finset.mem_filter.mp hy).2
  have low : G.degree y ≤ 13 := by
    by_contra! big
    let d : G.Dart := ⟨(y,x),adj⟩
    have deg : G.degree y = G.degree y - 5 + 5 := (Nat.sub_add_cancel (by omega)).symm
    exact long_rim A small pt d deg cheap (by omega)
  obtain ⟨d,l,r⟩ := adj.symm
  have out : outer D d = y := r
  refine ⟨d,l,?_⟩
  rw [out]
  have size : G.degree y = (rim D y).card := degree_eq_face_darts A small pt y
  exact ⟨high.trans_eq size,size.symm.trans_le low,cheap⟩

end
end FourColor.Augment.Local.Port.Wheel
