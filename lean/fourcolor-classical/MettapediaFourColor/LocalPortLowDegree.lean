import MettapediaFourColor.LocalPortLowFaces

/-!
# The pentagon subgraph has maximum degree three

The two cases are a full circle, or a gap followed by at least
one more gap in the next three places.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.LowFaces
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

open Layer.Bend
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

theorem gaps (P : Fin 5 → Prop) [DecidablePred P]
    (free : ∀ i, P i → P (i + 1) → P (i + 1 + 1) → False) :
    (Finset.univ.filter P).card ≤ 3 := by
  have gap : ∃ i, ¬P i := by
    by_contra! h
    exact free 0 (h _) (h _) (h _)
  obtain ⟨i,hi⟩ := gap
  have second : ∃ j, j ≠ i ∧ ¬P j := by
    by_contra! h
    exact free (i + 1) (h _ (by omega)) (h _ (by omega)) (h _ (by omega))
  obtain ⟨j,ne,hj⟩ := second
  have sub : Finset.univ.filter P ⊆ ((Finset.univ : Finset (Fin 5)).erase i).erase j := by
    intro k hk
    have pk := (Finset.mem_filter.mp hk).2
    exact Finset.mem_erase.mpr ⟨fun e => hj (e ▸ pk),
      Finset.mem_erase.mpr ⟨fun e => hi (e ▸ pk),Finset.mem_univ _⟩⟩
  apply (Finset.card_le_card sub).trans
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _)]
  decide

include sphere g in
theorem degree_bound (cl : Clear D) (x : Face D) : (lows D).degree x ≤ 3 := by
  rw [← card_neighborFinset_eq_degree]
  by_cases hx : small D x
  · obtain ⟨l,hl⟩ := exists_dartOrbitFace_eq D.toRotationSystem x
    obtain ⟨d,cy,_⟩ := Dual.index (D := D) (m := l) (u := x) hl
      (show (Dual.rim D x).card = 5 from hx)
    let P := fun i => small D (outer D (d i))
    have no : ∀ i, P i → P (i + 1) → P (i + 1 + 1) → False := by
      intro i a c e
      apply cl (d (i + 1)) (by rw [cy.mem]; exact hx) c
      · rw [cy.next]; exact e
      have eq := preceding sphere g (d i)
      rw [cy.next] at eq
      rw [eq]; exact a
    refine le_trans (Finset.card_le_card ?_)
      ((Finset.card_image_le (f := outer D ∘ d)).trans (gaps P no))
    intro y hy
    obtain ⟨⟨_,m,_,a,rfl⟩,_,sy⟩ := (mem_neighborFinset _ _ _).mp hy
    obtain ⟨i,rfl⟩ := cy.onto m ((on_rim _).mpr a)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,sy⟩,rfl⟩
  have eq : (lows D).neighborFinset x = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun _ h => hx ((mem_neighborFinset _ _ _).mp h).2.1
  rw [eq,Finset.card_empty]; decide

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.LowFaces
