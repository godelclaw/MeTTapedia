import MettapediaFourColor.NativeBandDeletion

/-!
# Exactly two deleted neighbours at each native band end

Complete interior stars identify every crossing edge. At an end row its
two deleted endpoints are prescribed original vertices. Injectivity makes
them distinct, so the degree loss is exactly two, independently of the
remaining exterior stars.
-/
namespace FourColor.NativeBandCells.Cells
open SimpleGraph Equiv Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalOverlap CylinderDarts BandStarGeometry

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V I : Type*} [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] {G : SimpleGraph V} {rotation : Data G}
  {c : Equiv.Perm I} {k : ℕ} (s : NativeBandCells.Cells G rotation c k)
  (positive : 0 < k)

def innerRow (side : Bool) : Fin k :=
  ⟨if side then k-1 else 0,by cases side <;> simp <;> omega⟩

def near (side : Bool) (i : I) (other : Bool) : V :=
  s.hom (middle k (innerRow positive side),
    if other then (if side then c i else c.symm i) else i)

theorem near_deleted (side : Bool) (i : I) (other : Bool) :
    s.near positive side i other ∉ s.keep := by
  change s.hom _ ∉ s.removedᶜ
  exact fun h => (Finset.mem_compl.mp h) (s.interior_removed _ _)

theorem near_distinct (noFixed : ∀ i, c i ≠ i) (side : Bool) (i : I) :
    s.near positive side i false ≠ s.near positive side i true := by
  intro equal
  have columns := congrArg (fun p : Row k × I => p.2) (s.injective equal)
  cases side
  · change i = c.symm i at columns
    exact noFixed i ((congrArg c columns).trans (c.apply_symm_apply i))
  · change i = c i at columns
    exact noFixed i columns.symm

theorem near_adjacent (noFixed : ∀ i, c i ≠ i) (side : Bool) (i : I) (other : Bool) :
    G.Adj (s.endPoint side i) (s.near positive side i other) := by
  cases side
  · have first : below k (innerRow positive false) = endRow (k := k) false := rfl
    cases other
    · change G.Adj (s.hom (endRow false,i))
        (s.hom (middle k (innerRow positive false),i))
      simpa only [neighbour,first] using
        (s.hom.map_rel (adjacent c k noFixed (innerRow positive false) i 4)).symm
    · change G.Adj (s.hom (endRow false,i))
        (s.hom (middle k (innerRow positive false),c.symm i))
      simpa only [neighbour,first,c.apply_symm_apply] using
        (s.hom.map_rel (adjacent c k noFixed (innerRow positive false) (c.symm i) 5)).symm
  · have last : above k (innerRow positive true) = endRow (k := k) true := by
      apply Fin.ext
      dsimp only [above,innerRow,endRow]
      simp only [ite_true,Fin.val_last]
      omega
    cases other
    · change G.Adj (s.hom (endRow true,i))
        (s.hom (middle k (innerRow positive true),i))
      simpa only [neighbour,last] using
        (s.hom.map_rel (adjacent c k noFixed (innerRow positive true) i 1)).symm
    · change G.Adj (s.hom (endRow true,i))
        (s.hom (middle k (innerRow positive true),c i))
      simpa only [neighbour,last,c.symm_apply_apply] using
        (s.hom.map_rel (adjacent c k noFixed (innerRow positive true) (c i) 2)).symm

variable (tri : Triangular rotation) (cyclic : rotation.IsVertexwiseCyclic)
  (noFixed : ∀ i, c i ≠ i)

include tri cyclic noFixed in
theorem crossing_near (side : Bool) (i : I) (v : V)
    (edge : G.Adj (s.endPoint side i) v) (deleted : v ∉ s.keep) :
    ∃ other, s.near positive side i other = v := by
  have member : v ∈ s.removed := by simpa only [keep,Finset.mem_compl,not_not] using deleted
  obtain ⟨r,j,rfl⟩ := (s.removed_iff v).mp member
  obtain ⟨a,equal⟩ := s.star tri r j cyclic noFixed _ edge.symm
  have point : neighbour c k r j a = (endRow side,i) := s.injective equal
  have rows := congrArg (fun p : Row k × I => p.1.val) point
  have columns := congrArg (fun p : Row k × I => p.2) point
  have bound := r.isLt
  cases side <;> fin_cases a <;>
    dsimp only [neighbour,middle,above,below,endRow,Fin.val_zero,Fin.val_last] at rows columns <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,Fin.val_zero,Fin.val_last] at rows
  all_goals try omega
  · have same : r = innerRow positive false := Fin.ext rows
    have col : j = i := columns
    subst j
    subst r
    exact ⟨false,rfl⟩
  · have same : r = innerRow positive false := Fin.ext rows
    have col : j = c.symm i := c.eq_symm_apply.mpr columns
    subst j
    subst r
    exact ⟨true,rfl⟩
  · have same : r = innerRow positive true := Fin.ext (by change r.val = k-1; omega)
    have col : j = i := columns
    subst j
    subst r
    exact ⟨false,rfl⟩
  · have same : r = innerRow positive true := Fin.ext (by change r.val = k-1; omega)
    have col : j = c i := c.symm_apply_eq.mp columns
    subst j
    subst r
    exact ⟨true,rfl⟩

include tri cyclic noFixed in
theorem lost_neighbours (side : Bool) (i : I) :
    G.neighborFinset (s.endPoint side i) \ s.keep =
      {s.near positive side i false,s.near positive side i true} := by
  ext v
  simp only [Finset.mem_sdiff,SimpleGraph.mem_neighborFinset,
    Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨edge,deleted⟩
    obtain ⟨other,rfl⟩ := s.crossing_near positive tri cyclic noFixed side i v edge deleted
    cases other
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨s.near_adjacent positive noFixed side i false,s.near_deleted positive side i false⟩
    · exact ⟨s.near_adjacent positive noFixed side i true,s.near_deleted positive side i true⟩

end
end FourColor.NativeBandCells.Cells
