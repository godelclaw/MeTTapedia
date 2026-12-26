import MettapediaFourColor.LocalPortOddOffers

/-!
# Distinct offers in a common direction

A pentagon offers at least one edge. Two pentagons may give the same
edge, but a third cannot. Keep that factor of two before averaging.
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


open Finset

def choices (D : Data G) (f : Sym2 V → Ink) (t : Ink) : Finset (Sym2 V) :=
  (univ.filter fun n : G.Dart => Offer D f (left D n) n ∧ f n.edge = t).image (·.edge)

theorem chosen {e : Sym2 V} {t : Ink} :
    e ∈ choices D f t ↔ ∃ n : G.Dart, Offer D f (left D n) n ∧ f n.edge = t ∧ n.edge = e := by
  simp only [choices,mem_image,mem_filter,mem_univ,true_and,and_assoc]

def sponsors (D : Data G) (e : Sym2 V) : Finset (Face D) :=
  univ.filter fun u => ∃ n : G.Dart, n.edge = e ∧ left D n = u

theorem sponsor_bound (D : Data G) (e : Sym2 V) : (sponsors D e).card ≤ 2 := by
  by_cases ex : ∃ n : G.Dart, n.edge = e
  · obtain ⟨n,rfl⟩ := ex
    suffices sponsors D n.edge ⊆ {left D n,outer D n} from
      (card_le_card this).trans card_le_two
    intro x h
    obtain ⟨t,eq,rfl⟩ := (mem_filter.mp h).2
    rcases (dart_edge_eq_iff t n).mp eq with rfl|rfl <;> simp [outer]
  suffices sponsors D e = ∅ by simp [this]
  apply eq_empty_of_forall_notMem
  intro u h
  obtain ⟨t,eq,_⟩ := (mem_filter.mp h).2
  exact ex ⟨t,eq⟩

include sphere g in
theorem common_direction (h : Single G m.fst m.snd f) :
    ∃ t : Ink, t ≠ 0 ∧ 2 ≤ (choices D f t).card ∧
      (reserveFaces D m).card ≤ 6 * (choices D f t).card := by
  let T := univ.erase (0 : Ink)
  have size : T.card = 3 := by decide
  obtain ⟨t,ht,top⟩ := exists_max_image T (fun i => (choices D f i).card)
    (card_pos.mp (by omega))
  have sub : reserveFaces D m ⊆ T.biUnion fun i => (choices D f i).biUnion (sponsors D) := by
    intro u hu
    obtain ⟨s,w⟩ := (mem_filter.mp hu).2
    obtain ⟨n,o⟩ := offer sphere g h s w
    refine mem_biUnion.mpr ⟨f n.edge,mem_erase.mpr ⟨o.clean n o.incident,mem_univ _⟩,
      mem_biUnion.mpr ⟨n.edge,chosen.mpr ⟨n,?_,rfl,rfl⟩,
        mem_filter.mpr ⟨mem_univ _,n,rfl,o.incident⟩⟩⟩
    exact (show left D n = u from o.incident).symm ▸ o
  have bound : (reserveFaces D m).card ≤ 6 * (choices D f t).card := by
    apply (card_le_card sub).trans
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _i ∈ T, (choices D f t).card * 2 := by
        apply sum_le_sum
        intro i hi
        apply card_biUnion_le.trans
        have b := sum_le_sum (s := choices D f i) (fun e _ => sponsor_bound D e)
        simp only [Finset.sum_const,smul_eq_mul] at b
        exact b.trans (Nat.mul_le_mul_right _ (top i hi))
      _ = _ := by rw [Finset.sum_const,smul_eq_mul,size]; omega
  have n := reserve_size sphere g m
  exact ⟨t,(mem_erase.mp ht).1,by omega,bound⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
