import MettapediaFourColor.LocalPortOppositeChange

/-!
# Counting forced gaps, independently of any search

Count all odd facial orbits. Each needs at least one incident
spoke carrying zero and each such edge accounts for at most two
odd orbits. The curvature supply gives at least twelve.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Layer.Bend LowFaces
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

variable {S A : Face D → Prop} {a c k : Face D → F2}


variable {F H : SimpleGraph V} {i₀ j₀ u₀ v₀ : V}

namespace Opposite

open Finset

def odds (D : Data G) : Finset (Face D) :=
  univ.filter fun x => ¬ Even (Dual.rim D x).card

def holes (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V → Ink) : Finset (Sym2 V) :=
  (univ.filter fun l : G.Dart => f l.edge = 0).image (·.edge)

def flanks (D : Data G) (e : Sym2 V) : Finset (Face D) :=
  univ.filter fun x => ∃ l : G.Dart, l.edge = e ∧ tipAt D l = x

theorem two_flanks (D : Data G) (e : Sym2 V) : (flanks D e).card ≤ 2 := by
  by_cases ex : ∃ n : G.Dart, n.edge = e
  · obtain ⟨n,rfl⟩ := ex
    suffices flanks D n.edge ⊆ {tipAt D n,tipAt D n.symm} from
      (card_le_card this).trans card_le_two
    intro x h
    obtain ⟨t,eq,rfl⟩ := (mem_filter.mp h).2
    rcases (dart_edge_eq_iff t n).mp eq with rfl|rfl <;> simp
  suffices flanks D e = ∅ by simp [this]
  apply eq_empty_of_forall_notMem
  intro u h
  obtain ⟨t,eq,_⟩ := (mem_filter.mp h).2
  exact ex ⟨t,eq⟩

include sphere g in
theorem twelve_odd : 12 ≤ (odds D).card := by
  apply (ShortFaces.twelve D.toRotationSystem sphere (Contact.girth D sphere g)).trans
  apply card_le_card
  intro x hx
  have eq : (Dual.rim D x).card = 5 := (mem_filter.mp hx).2.1
  apply mem_filter.mpr
  rw [eq]
  exact ⟨mem_univ _,by decide⟩

include sphere g in
theorem count_marks (s : Cover D A) (z : Boundary G f 0)
    (p : HoldsMatching (G := G) (middle D A) f) :
    (odds D).card ≤ (holes G f).card * 2 ∧ 6 ≤ (holes G f).card := by
  have sub : odds D ⊆ (holes G f).biUnion (flanks D) := by
    intro x hx
    obtain ⟨l,e,h⟩ := unavoidable sphere g s (mem_filter.mp hx).2 z p
    have u : (spoke D l).edge ∈ holes G f :=
      mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    exact mem_biUnion.mpr ⟨_,u,mem_filter.mpr ⟨mem_univ _,(spoke D l).symm,
      by simp,(third sphere g l).trans e⟩⟩
  have b := sum_le_sum (s := holes G f) (fun e _ => two_flanks D e)
  simp only [Finset.sum_const,smul_eq_mul] at b
  have size := (card_le_card sub).trans (card_biUnion_le.trans b)
  have old := twelve_odd sphere g
  exact ⟨size,by omega⟩

end Opposite


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
