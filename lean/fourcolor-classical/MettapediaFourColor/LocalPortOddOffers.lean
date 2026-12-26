import MettapediaFourColor.LocalPortOddPentagon

/-!
# Supply of secondary gaps from the geometry of the original field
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

structure Offer (D : Data G) (f : Sym2 V → Ink) (u : Face D) (n : G.Dart) : Prop where
  incident : left D n = u
  pentagon : small D u
  clean : ∀ t : G.Dart, left D t = u → f t.edge ≠ 0
  solo : ∀ t : G.Dart, left D t = u → f t.edge = f n.edge → t.edge = n.edge

include sphere g in
theorem offer (h : Single G m.fst m.snd f) (sz : small D u) (away : u ∉ halo D m) :
    ∃ n : G.Dart, Offer D f u n := by
  obtain ⟨l,hl⟩ := exists_dartOrbitFace_eq D.toRotationSystem u
  obtain ⟨d,cy,_⟩ := Dual.index (D := D) (m := l) (u := u) hl
    (show (Dual.rim D u).card = 5 from sz)
  obtain ⟨p,_,mark,read⟩ := normalize (m := m) sphere g h
  have adj (i : Fin 5) : f (d i).edge ≠ f (d (i+1)).edge := by
    intro eq
    rw [← read,← read,cy.mem,cy.mem] at eq
    have same := add_left_cancel eq
    apply clear_spoke (n := d i) sphere g away (cy.mem i)
    apply (mark _).mp
    rw [beside,behind sphere g,cy.next]
    exact same.symm
  obtain ⟨i,only⟩ := lone (fun i => f (d i).edge) adj
  refine ⟨d i,cy.mem i,sz,?_,?_⟩
  · intro t tu z
    exact clear_rim away tu ((h.zero _ _ t.adj).mp z)
  intro t tu eq
  obtain ⟨j,rfl⟩ := cy.onto t ((on_rim _).mpr tu)
  rw [only j eq]

def reserveFaces (D : Data G) (m : G.Dart) :=
  Finset.univ.filter fun u => small D u ∧ u ∉ halo D m

include sphere g in
theorem reserve_size (m : G.Dart) : 8 ≤ (reserveFaces D m).card := by
  have many := ShortFaces.twelve D.toRotationSystem sphere (Contact.girth D sphere g)
  have size : (halo D m).card ≤ 4 := by
    unfold halo
    refine le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right ?_ 1)
    refine le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right ?_ 1)
    exact Finset.card_le_two
  have sub : Finset.univ.filter (ShortFaces.Good D.toRotationSystem) ⊆
      reserveFaces D m ∪ halo D m := by
    intro u hu
    by_cases e : u ∈ halo D m
    · exact Finset.mem_union.mpr (.inr e)
    exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hu).2.1,e⟩))
  have b := (many.trans (Finset.card_le_card sub)).trans (Finset.card_union_le _ _)
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
