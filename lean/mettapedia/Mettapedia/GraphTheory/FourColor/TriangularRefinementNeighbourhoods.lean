import Mettapedia.GraphTheory.FourColor.TriangularRefinementFaceLengths
import Mettapedia.GraphTheory.FourColor.ShortFacialBridgeFreedom

/-!
# Distinct neighbours in the literal refined map

Different interior sides lead to different elementary triangles. Boundary
sides lead to another coarse cell; distinct original coarse neighbours
separate different boundary sides. Together these statements retain the
full fine edge incidence and supply bridge-freedom through the short-face
law, without a table of fine vertex cuts.
-/

namespace Mettapedia.GraphTheory.FourColor.TriangularRefinementNeighbourhoods

open TriangularRefinement TriangularCellSubdivision TriangularRefinementFaceLengths
open GoertzelV24RotationEdgeBridge

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {C : Type} (A : Coarse C) [Fintype C] [DecidableEq C]
  {k : ℕ}

/-- Only boundary sides can share a fixed cell vertex under the partial
cell involution. Two actual interior sides have distinct neighbours. -/
theorem internal_neighbours (t : Triangle k) (s s' : Fin 3)
    (hs : ¬ Boundary (t,s)) (hs' : ¬ Boundary (t,s'))
    (same : (TriangularCellSubdivision.flip (t,s)).1 =
      (TriangularCellSubdivision.flip (t,s')).1) : s = s' := by
  rcases t with ⟨⟨b,i,j⟩,bound⟩
  cases b
  · have h : i.val+j.val < k := by simpa using bound
    change (TriangularCellSubdivision.flip (up k i.val j.val h,s)).1 =
      (TriangularCellSubdivision.flip (up k i.val j.val h,s')).1 at same
    have zero (hn : ¬ Boundary (up k i.val j.val h,(0 : Fin 3))) : 0 < j.val := by
      by_contra positive
      apply hn
      exact ⟨rfl,Or.inl ⟨rfl,by change j.val = 0; omega⟩⟩
    have one (hn : ¬ Boundary (up k i.val j.val h,(1 : Fin 3))) :
        i.val+j.val+1 < k := by
      by_contra interior
      apply hn
      exact ⟨rfl,Or.inr (Or.inl ⟨rfl,by change i.val+j.val+1 = k; omega⟩)⟩
    have two (hn : ¬ Boundary (up k i.val j.val h,(2 : Fin 3))) : 0 < i.val := by
      by_contra positive
      apply hn
      exact ⟨rfl,Or.inr (Or.inr ⟨rfl,by change i.val = 0; omega⟩)⟩
    have ne01 (hz : 0 < j.val) (ho : i.val+j.val+1 < k) :
        (TriangularCellSubdivision.flip (up k i.val j.val h,0)).1 ≠
          (TriangularCellSubdivision.flip (up k i.val j.val h,1)).1 := by
      rw [flip_up_zero _ _ _ _ hz,flip_up_one _ _ _ _ ho]
      intro eq
      have coords := congrArg (fun t : Triangle k => t.1.2.2.val) eq
      change j.val-1 = j.val at coords
      omega
    have ne02 (hz : 0 < j.val) (ht : 0 < i.val) :
        (TriangularCellSubdivision.flip (up k i.val j.val h,0)).1 ≠
          (TriangularCellSubdivision.flip (up k i.val j.val h,2)).1 := by
      rw [flip_up_zero _ _ _ _ hz,flip_up_two _ _ _ _ ht]
      intro eq
      have coords := congrArg (fun t : Triangle k => t.1.2.1.val) eq
      change i.val = i.val-1 at coords
      omega
    have ne12 (ho : i.val+j.val+1 < k) (ht : 0 < i.val) :
        (TriangularCellSubdivision.flip (up k i.val j.val h,1)).1 ≠
          (TriangularCellSubdivision.flip (up k i.val j.val h,2)).1 := by
      rw [flip_up_one _ _ _ _ ho,flip_up_two _ _ _ _ ht]
      intro eq
      have coords := congrArg (fun t : Triangle k => t.1.2.1.val) eq
      change i.val = i.val-1 at coords
      omega
    fin_cases s <;> fin_cases s'
    · rfl
    · exact False.elim (ne01 (zero hs) (one hs') same)
    · exact False.elim (ne02 (zero hs) (two hs') same)
    · exact False.elim (ne01 (zero hs') (one hs) same.symm)
    · rfl
    · exact False.elim (ne12 (one hs) (two hs') same)
    · exact False.elim (ne02 (zero hs') (two hs) same.symm)
    · exact False.elim (ne12 (one hs') (two hs) same.symm)
    · rfl
  · have h : i.val+j.val+1 < k := by simpa using bound
    change (TriangularCellSubdivision.flip (down k i.val j.val h,s)).1 =
      (TriangularCellSubdivision.flip (down k i.val j.val h,s')).1 at same
    fin_cases s <;> fin_cases s'
    all_goals first | rfl | skip
    all_goals
      have coords := congrArg (fun t : Triangle k => (t.1.2.1.val,t.1.2.2.val)) same
      simp [TriangularCellSubdivision.flip,up,down] at coords

variable [NeZero k]

/-- A geometric condition on the original cells, independent of fine
colourings or repair histories. -/
def CoarseNeighboursDistinct : Prop :=
  ∀ c : C, ∀ s s' : Fin 3, (A.mate (c,s)).1 = (A.mate (c,s')).1 → s = s'

theorem neighbour_injective (simple : CoarseNeighboursDistinct A) :
    ShortFacialBridgeFreedom.NeighbourInjective (map (k := k) A) := by
  rintro ⟨c,t,s⟩ ⟨c',t',s'⟩ atOrigin atOther
  change (c,t) = (c',t') at atOrigin
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj atOrigin
  simp only [map_alpha,map_vert] at atOther
  have cells := congrArg Prod.fst atOther
  by_cases hs : Boundary (t,s)
  · by_cases hs' : Boundary (t,s')
    · simp only [TriangularRefinement.flip,hs,hs',ite_true] at cells
      exact congrArg (fun side => (c,(t,side))) (simple c s s' cells)
    · simp only [TriangularRefinement.flip,hs,hs',ite_true,ite_false] at cells
      exact False.elim (A.separate (c,s) cells)
  · by_cases hs' : Boundary (t,s')
    · simp only [TriangularRefinement.flip,hs,hs',ite_true,ite_false] at cells
      exact False.elim (A.separate (c,s') cells.symm)
    · rw [flip_interior A c _ hs,flip_interior A c _ hs'] at atOther
      exact congrArg (fun side => (c,(t,side)))
        (internal_neighbours t s s' hs hs' (congrArg Prod.snd atOther))

/-- The uniform source face law and coarse neighbour condition establish
actual bridge-freedom at every positive frequency. -/
theorem bridge_free (simple : CoarseNeighboursDistinct A)
    (short : ∀ q, (coarseFace A q).card = 5 ∨ (coarseFace A q).card = 6) :
    EdgeBridgeFree (map (k := k) A) := by
  apply ShortFacialBridgeFreedom.bridge_free (map A) (map_cubic3 A).moves
    (neighbour_injective A simple)
  intro d
  rcases short_faces_of_coarse A short d with h | h <;> omega

end
end Mettapedia.GraphTheory.FourColor.TriangularRefinementNeighbourhoods
