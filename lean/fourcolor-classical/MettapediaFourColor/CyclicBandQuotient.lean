import MettapediaFourColor.CyclicBandContext

/-!
# The geometric collapse underlying a cyclic-band fold

For geometry, collapse each initial vertical column segment. For colour
reconstruction, use the distinct noncollapsing fold already proved in
`CyclicBandFold`. Both maps have the same smaller graph as target. The
collapse gives the exact graph quotient, not a colouring homomorphism.
Native spherical realization of that quotient is a further obligation.
-/
namespace FourColor.CyclicBandQuotient
open SimpleGraph

variable {I : Type*} (c : Equiv.Perm I)

def row (k p : ℕ) (r : Fin (k+2*p+2)) : Fin (k+2) :=
  ⟨r.val-2*p,by have bound := r.isLt; omega⟩

def map (k p : ℕ) (v : CyclicBandFold.Vertex (k+2*p) I) : CyclicBandFold.Vertex k I :=
  (row k p v.1,v.2)

def liftRow (k p : ℕ) (r : Fin (k+2)) : Fin (k+2*p+2) :=
  ⟨r.val+2*p,by have bound := r.isLt; omega⟩

def lift (k p : ℕ) (v : CyclicBandFold.Vertex k I) : CyclicBandFold.Vertex (k+2*p) I :=
  (liftRow k p v.1,v.2)

@[simp] theorem map_lift (k p : ℕ) (v : CyclicBandFold.Vertex k I) :
    map k p (lift k p v) = v := by
  rcases v with ⟨r,i⟩
  apply Prod.ext
  · apply Fin.ext
    simp [map,lift,row,liftRow]
  · rfl

theorem surjective (k p : ℕ) : Function.Surjective (map k p (I := I)) :=
  fun v => ⟨lift k p v,map_lift k p v⟩

@[simp] theorem first_fixed (k p : ℕ) (i : I) : map k p (0,i) = (0,i) := by
  apply Prod.ext
  · apply Fin.ext
    simp [map,row]
  · rfl

theorem last_fixed (k p : ℕ) (i : I) :
    map k p (Fin.last (k+2*p+1),i) = (Fin.last (k+1),i) := by
  apply Prod.ext
  · apply Fin.ext
    simp only [map,row,Fin.val_last]
    omega
  · rfl

theorem mapped_rel (k p : ℕ) {v w : CyclicBandFold.Vertex (k+2*p) I}
    (edge : CyclicBandFold.rel c (k+2*p) v w) :
    map k p v = map k p w ∨
      CyclicBandFold.rel c k (map k p v) (map k p w) ∨
      CyclicBandFold.rel c k (map k p w) (map k p v) := by
  rcases v with ⟨r,i⟩
  rcases w with ⟨s,j⟩
  rcases edge with ⟨rfl,next⟩ | ⟨next,columns⟩
  · exact Or.inr (Or.inl (Or.inl ⟨rfl,next⟩))
  · change r.val+1 = s.val at next
    by_cases same : row k p r = row k p s
    · rcases columns with rfl | diagonal
      · exact Or.inl (Prod.ext same rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨same.symm,diagonal⟩))
    · have step : (row k p r).val+1 = (row k p s).val := by
        have different : r.val-2*p ≠ s.val-2*p := fun eq => same (Fin.ext eq)
        change r.val-2*p+1 = s.val-2*p
        omega
      exact Or.inr (Or.inl (Or.inr ⟨step,columns⟩))

theorem lifted_rel (k p : ℕ) {v w : CyclicBandFold.Vertex k I}
    (edge : CyclicBandFold.rel c k v w) :
    CyclicBandFold.rel c (k+2*p) (lift k p v) (lift k p w) := by
  rcases v with ⟨r,i⟩
  rcases w with ⟨s,j⟩
  rcases edge with ⟨rfl,next⟩ | ⟨next,columns⟩
  · exact Or.inl ⟨rfl,next⟩
  · change r.val+1 = s.val at next
    exact Or.inr ⟨by change r.val+2*p+1 = s.val+2*p; omega,columns⟩

theorem weak_map (noFixed : ∀ i, c i ≠ i) (k p : ℕ)
    {v w : CyclicBandFold.Vertex (k+2*p) I}
    (edge : (CyclicBandFold.graph c (k+2*p)).Adj v w) :
    map k p v = map k p w ∨
      (CyclicBandFold.graph c k).Adj (map k p v) (map k p w) := by
  rcases edge with ⟨_,forward | backward⟩
  · rcases mapped_rel c k p forward with same | direct | reverse
    · exact Or.inl same
    · exact Or.inr ⟨CyclicBandFold.rel_distinct c noFixed direct,Or.inl direct⟩
    · exact Or.inr ⟨(CyclicBandFold.rel_distinct c noFixed reverse).symm,Or.inr reverse⟩
  · rcases mapped_rel c k p backward with same | direct | reverse
    · exact Or.inl same.symm
    · exact Or.inr ⟨(CyclicBandFold.rel_distinct c noFixed direct).symm,Or.inr direct⟩
    · exact Or.inr ⟨CyclicBandFold.rel_distinct c noFixed reverse,Or.inl reverse⟩

/-- All target edges, and only those edges, are the nonloop images of
source edges. The collapse is not used for colouring reconstruction. -/
theorem graph_map (noFixed : ∀ i, c i ≠ i) (k p : ℕ) :
    (CyclicBandFold.graph c (k+2*p)).map (map k p) = CyclicBandFold.graph c k := by
  ext v w
  constructor
  · rintro ⟨different,a,b,edge,rfl,rfl⟩
    exact (weak_map c noFixed k p edge).resolve_left different
  · intro edge
    refine ⟨edge.ne,lift k p v,lift k p w,?_,map_lift k p v,map_lift k p w⟩
    rcases edge with ⟨_,direct | reverse⟩
    · have lifted := lifted_rel c k p direct
      exact ⟨CyclicBandFold.rel_distinct c noFixed lifted,Or.inl lifted⟩
    · have lifted := lifted_rel c k p reverse
      exact ⟨(CyclicBandFold.rel_distinct c noFixed lifted).symm,Or.inr lifted⟩

end FourColor.CyclicBandQuotient
