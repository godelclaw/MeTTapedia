import MettapediaFourColor.PortedSphereGeometry
import MettapediaFourColor.CappedAnnulusCluster

/-!
# Supplied native contraction fibres at a mesh hole

An inserted disk supplies its connected contraction fibre. Every retained
vertex of that disk attaches to the independently connected mesh. The
other five disk trees remain intact. These facts supply a connected actual
exterior and hence a faithful planar carrier with strict original-dart
descent whenever an internal edge is contracted.
-/

namespace FourColor.PortedSphereCluster

open SimpleGraph AnnularCapData PortedSphereData PortedSphereAssembly
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation ExceptionalOverlap
set_option backward.isDefEq.respectTransparency false

noncomputable section

variable (M : PortedSphereData.Certified) (T : Port → CapData)
  (p : Port) {B : CapData} {P : CappedAnnulus.CapMap (T p) B}
  (S : CappedAnnulus.CapCluster P)

def region : Set (Vertex M T) := {v | ∃ u ∈ S.cluster, child M T p u = v}

theorem core_outside (u : Core M.toRaw) : .inl u ∉ region M T p S := by
  rintro ⟨v,_,same⟩
  cases same

theorem child_inside (v : Fin (T p).size) :
    child M T p v ∈ region M T p S ↔ v ∈ S.cluster := by
  constructor
  · rintro ⟨w,inside,same⟩
    have equal : w = v := by simpa [child,Sigma.mk.inj_iff] using same
    rwa [← equal]
  · intro inside
    exact ⟨v,inside,rfl⟩

theorem other_outside (q : Port) (different : q ≠ p) (v : Fin (T q).size) :
    child M T q v ∉ region M T p S := by
  rintro ⟨w,_,same⟩
  exact different (congrArg Sigma.fst (Sum.inr.inj same)).symm

theorem cluster_connected : ((graph M T).induce (region M T p S)).Connected := by
  let f : (T p).graph.induce S.cluster →g (graph M T).induce (region M T p S) := {
    toFun := fun v => ⟨child M T p v.val,(child_inside M T p S v.val).mpr v.property⟩
    map_rel' := fun edge => (child_adj M T p _ _).mpr edge }
  apply S.connected.map f
  rintro ⟨v,w,inside,same⟩
  exact ⟨⟨w,inside⟩,Subtype.ext same⟩

def exteriorParent : Vertex M T → Vertex M T
  | .inl u => .inl (M.parent u)
  | .inr ⟨q,v⟩ => if h : q = p
      then .inl (M.ring p (S.outsideColumn false (h ▸ v)))
      else PortedSphereAssembly.parent M T (.inr ⟨q,v⟩)

theorem parent_outside (v : Vertex M T) : exteriorParent M T p S v ∉ region M T p S := by
  rcases v with u | ⟨q,v⟩
  · exact core_outside M T p S _
  · by_cases same : q = p
    · subst q
      simp only [exteriorParent,dite_eq_left rfl]
      exact core_outside M T p S _
    · simp only [exteriorParent,dite_eq_right same,PortedSphereAssembly.parent]
      split
      · exact core_outside M T p S _
      · exact other_outside M T p S q same _

theorem exterior_descending (v : Vertex M T) (outside : v ∉ region M T p S)
    (different : v ≠ .inl M.root) :
    (graph M T).Adj v (exteriorParent M T p S v) ∧
      rank M T (exteriorParent M T p S v) < rank M T v := by
  rcases v with u | ⟨q,v⟩
  · exact descending M T (.inl u) different
  · by_cases same : q = p
    · subst q
      have retained : v ∉ S.cluster := fun h => outside ((child_inside M T p S v).mpr h)
      simp only [exteriorParent,dite_eq_left rfl]
      refine ⟨⟨S.outsideColumn false v,rfl,S.outsideAttached false v retained⟩,?_⟩
      have bounded := M.rankSmall (M.ring p (S.outsideColumn false v))
      change M.rank (M.ring p (S.outsideColumn false v)) < M.rankBound+1+(T p).rank v
      omega
    · simpa only [exteriorParent,dite_eq_right same] using
        descending M T (.inr ⟨q,v⟩) different

theorem exterior_connected : ((graph M T).induce (region M T p S)ᶜ).Connected := by
  let root : {v : Vertex M T // v ∉ region M T p S} :=
    ⟨.inl M.root,core_outside M T p S M.root⟩
  let parent (v : {v : Vertex M T // v ∉ region M T p S}) :=
    (⟨exteriorParent M T p S v.val,parent_outside M T p S v.val⟩ :
      {v : Vertex M T // v ∉ region M T p S})
  apply RankedGraphConnectivity.connected _ root parent (fun v => rank M T v.val)
  intro v different
  exact exterior_descending M T p S v.val v.property
    (fun same => different (Subtype.ext same))

theorem crosses : ∃ v ∈ region M T p S, ∃ w ∉ region M T p S, (graph M T).Adj v w :=
  ⟨child M T p (T p).gate,(child_inside M T p S _).mpr S.gate_inside,
    .inl (M.ring p 0),core_outside M T p S _,⟨0,rfl,(T p).gateAttached false⟩⟩

abbrev Dart := SingleClusterCarrier.Dart (G := graph M T) (region M T p S)
abbrev carrier := SingleClusterCarrier.carrier (rotation M T) (triangular M T) (region M T p S)

theorem planar_and_faithful : (carrier M T p S).Planar ∧
    ∀ a b : Dart M T p S, (carrier M T p S).CNode a b ↔
      SingleClusterQuotient.quotient (region M T p S) a.val.fst =
        SingleClusterQuotient.quotient (region M T p S) b.val.fst :=
  SingleClusterCarrier.planar_and_faithful (rotation M T) (triangular M T) (sphere M T)
    (region M T p S) (cluster_connected M T p S) (exterior_connected M T p S) (crosses M T p S)

theorem admissible : Hypermap.PlanarBridgelessPlainPrecubic (carrier M T p S).dual := by
  have planar := (planar_and_faithful M T p S).1
  exact ⟨⟨⟨(Hypermap.planar_dual _).mpr planar,
    (Hypermap.bridgeless_dual _).mpr (QuotientDartGeometry.loopless (rotation M T)
      (triangular M T) (SingleClusterQuotient.quotient (region M T p S)))⟩,
      (Hypermap.plain_dual _).mpr (QuotientDartGeometry.plain (rotation M T)
        (triangular M T) (SingleClusterQuotient.quotient (region M T p S)))⟩,
        QuotientDartGeometry.dual_precubic (rotation M T) (triangular M T)
          (SingleClusterQuotient.quotient (region M T p S))⟩

theorem strict_darts (u v : Fin (T p).size) (edge : (T p).graph.Adj u v)
    (hu : u ∈ S.cluster) (hv : v ∈ S.cluster) :
    Nat.card (Dart M T p S) < Nat.card (graph M T).Dart := by
  let d : (graph M T).Dart :=
    ⟨(child M T p u,child M T p v),(child_adj M T p u v).mpr edge⟩
  apply QuotientDartGeometry.strict_darts (SingleClusterQuotient.quotient (region M T p S)) d
  exact (SingleClusterQuotient.quotient_inside _ ((child_inside M T p S u).mpr hu)).trans
    (SingleClusterQuotient.quotient_inside _ ((child_inside M T p S v).mpr hv)).symm

end
end FourColor.PortedSphereCluster
