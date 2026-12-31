import MettapediaFourColor.ShoreRibbon

/-!
# A nonempty interior on each side supplies a starting site
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.RingCut
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
variable {W : Type} {H : SimpleGraph W} {R : Data H}
  {A B : Set W} {x y u v : W} {k : ℕ} [NeZero k] {z : Fin k → W}

variable (s : Fence H A B z) (conn : H.Connected)
include s

theorem Fence.shift (i : Fin k) : Fence H A B (fun j => z (i + j)) := by
  refine ⟨fun _ _ h => add_left_cancel (s.dist h),?_,?_,s.width,s.long,
    fun j => s.outside _,?_,s.apart,s.cut⟩
  · intro j
    rw [← add_assoc]
    exact s.rim _
  · intro j l e
    rcases s.chord _ _ e with g|g
    · exact .inl (add_left_cancel (by rw [← add_assoc]; exact g))
    exact .inr (add_left_cancel (by rw [← add_assoc]; exact g))
  intro v a b
  obtain ⟨j,rfl⟩ := s.all _ a b
  exact ⟨j - i,by rw [add_sub_cancel]⟩

include conn

theorem Fence.border (a : A.Nonempty) : ∃ i, ∃ v ∈ A, H.Adj (z i) v := by
  obtain ⟨x,h⟩ := a
  by_contra no
  have closed : ∀ ⦃i j⦄, H.Adj i j → i ∈ A → j ∈ A := by
    intro i j e m
    by_contra n
    obtain ⟨u,rfl⟩ := s.all _ n (fun g => s.cut m g e)
    exact no ⟨u,i,m,e.symm⟩
  exact (s.outside 0).1 (travel closed (conn x (z 0)) h)

variable [H.LocallyFinite] [Finite W]

omit [Finite W] in
theorem Fence.both (tri : Triangular R) (a : A.Nonempty) (b : B.Nonempty) :
    ∃ i, Site H A B (z i) := by
  obtain ⟨i,u⟩ := s.border conn a
  obtain ⟨j,v⟩ := s.symm.border conn b
  by_contra no
  let t (i : Fin k) := ∃ x ∈ A, H.Adj (z i) x
  have go : ∀ i, t i → t (i + 1) := by
    intro l d
    obtain ⟨x,c⟩ := next_corner (R := R) (s.rim l)
    have h := across c tri
    refine ⟨x,?_,h⟩
    by_contra m
    have n : x ∉ B := fun y => no ⟨l,d,x,y,c.2.1⟩
    exact s.gap l (s.rim l) c.2.1 (s.outside _).1 (s.outside _).2 m n h
  exact no ⟨j,follow t i u go j,v⟩

theorem Fence.full (cyc : R.IsVertexwiseCyclic) (tri : Triangular R)
    (a : A.Nonempty) (b : B.Nonempty) : Ribbon H A z := by
  obtain ⟨_,m⟩ := s.both conn tri a b
  exact s.ribbon cyc tri m

end
end FourColor.Augment.Local.Port.Dual.Moment.RingCut
