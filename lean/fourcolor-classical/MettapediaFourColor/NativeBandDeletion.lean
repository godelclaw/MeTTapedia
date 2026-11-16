import MettapediaFourColor.NativeBandCells

/-!
# The actual interior vertices deleted from a native band

Injectivity identifies the retained chart points with its two end rows.
The complete native stars then force every cut edge to meet one of those
rows. No inducedness, frontier or degree-six assumption is added.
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

def removed : Finset V := Finset.univ.image
  (fun p : Fin k × I => s.hom (middle k p.1,p.2))
def keep : Finset V := s.removedᶜ
def endRow (side : Bool) : Row k := if side then Fin.last (k+1) else 0
def endPoint (side : Bool) (i : I) := s.hom (endRow (k := k) side,i)

theorem removed_iff (v : V) : v ∈ s.removed ↔ ∃ r : Fin k, ∃ i,
    s.hom (middle k r,i) = v := by
  simp only [removed,Finset.mem_image,Finset.mem_univ,true_and,Prod.exists]

theorem point_removed (p : CyclicBandFold.Vertex k I) :
    s.hom p ∈ s.removed ↔ 0 < p.1.val ∧ p.1.val ≤ k := by
  constructor
  · intro member
    obtain ⟨r,i,equal⟩ := (s.removed_iff _).mp member
    have rows := congrArg (fun p => p.1.val) (s.injective equal)
    change r.val+1 = p.1.val at rows
    have bound := r.isLt
    omega
  · rintro ⟨positive,before⟩
    let r : Fin k := ⟨p.1.val-1,by omega⟩
    apply (s.removed_iff _).mpr
    refine ⟨r,p.2,congrArg s.hom (Prod.ext (Fin.ext ?_) rfl)⟩
    change p.1.val-1+1 = p.1.val
    omega

theorem point_kept (p : CyclicBandFold.Vertex k I) :
    s.hom p ∈ s.keep ↔ p.1 = 0 ∨ p.1 = Fin.last (k+1) := by
  rw [keep,Finset.mem_compl,s.point_removed]
  have bound := p.1.isLt
  simp only [Fin.ext_iff,Fin.val_zero,Fin.val_last]
  omega

theorem end_kept (side : Bool) (i : I) : s.endPoint side i ∈ s.keep := by
  apply (s.point_kept _).mpr
  cases side
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem interior_removed (r : Fin k) (i : I) : s.hom (middle k r,i) ∈ s.removed :=
  (s.removed_iff _).mpr ⟨r,i,rfl⟩

theorem removed_card : s.removed.card = k*Fintype.card I := by
  have injective : Function.Injective (fun p : Fin k × I => s.hom (middle k p.1,p.2)) := by
    intro p q equal
    have same := s.injective equal
    apply Prod.ext
    · apply Fin.ext
      have rows := congrArg (fun p => p.1.val) same
      change p.1.val+1 = q.1.val+1 at rows
      omega
    · exact congrArg (fun p : Row k × I => p.2) same
  rw [removed,Finset.card_image_of_injective _ injective]
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin]

theorem keep_count : s.keep.card+k*Fintype.card I = Fintype.card V := by
  have count := Finset.card_compl_add_card s.removed
  rw [s.removed_card] at count
  exact count

variable (tri : Triangular rotation) (cyclic : rotation.IsVertexwiseCyclic)
  (noFixed : ∀ i, c i ≠ i) (noDouble : ∀ i, c (c i) ≠ i)

include tri cyclic noFixed noDouble in
theorem removed_six (v : V) (outside : v ∉ s.keep) : G.degree v = 6 := by
  have member : v ∈ s.removed := by simpa only [keep,Finset.mem_compl,not_not] using outside
  obtain ⟨r,i,rfl⟩ := (s.removed_iff v).mp member
  exact s.degree tri r i cyclic noFixed noDouble

include tri cyclic noFixed in
theorem frontier (v : V) (retained : v ∈ s.keep) (w : V) (deleted : w ∉ s.keep)
    (edge : G.Adj v w) : ∃ side i, s.endPoint side i = v := by
  have member : w ∈ s.removed := by simpa only [keep,Finset.mem_compl,not_not] using deleted
  obtain ⟨r,i,rfl⟩ := (s.removed_iff w).mp member
  obtain ⟨j,equal⟩ := s.star tri r i cyclic noFixed v edge.symm
  have kept : s.hom (neighbour c k r i j) ∈ s.keep := equal.symm ▸ retained
  rcases (s.point_kept _).mp kept with first | last
  · refine ⟨false,(neighbour c k r i j).2,?_⟩
    have point : neighbour c k r i j = (endRow (k := k) false,(neighbour c k r i j).2) :=
      Prod.ext first rfl
    exact (congrArg s.hom point).symm.trans equal
  · refine ⟨true,(neighbour c k r i j).2,?_⟩
    have point : neighbour c k r i j = (endRow (k := k) true,(neighbour c k r i j).2) :=
      Prod.ext last rfl
    exact (congrArg s.hom point).symm.trans equal

end
end FourColor.NativeBandCells.Cells
