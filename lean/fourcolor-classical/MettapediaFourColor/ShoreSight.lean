import MettapediaFourColor.ShoreFence

/-!
# Both orientations of the entire boundary of a side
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

def back (z : Fin k → W) (i : Fin k) := z (-i)

theorem Fence.back (s : Fence H A B z) : Fence H A B (back z) := by
  have inv (i : Fin k) : -(i+1)+1 = -i := by abel
  refine ⟨fun _ _ h => neg_injective (s.dist h),?_,?_,s.width,s.long,
    fun _ => s.outside _,?_,s.apart,s.cut⟩
  · intro i
    exact (inv i ▸ s.rim (-(i+1))).symm
  · intro i j e
    rcases s.chord (-i) (-j) e with u|u
    · right
      exact neg_injective (by rw [neg_add, u]; abel)
    · left
      apply neg_injective
      rw [neg_add, u]
      abel
  · intro v l r
    obtain ⟨i,rfl⟩ := s.all _ l r
    exact ⟨-i,congrArg z (neg_neg _)⟩

variable [H.LocallyFinite]

theorem Oriented.back (o : Oriented R A B z) (tri : Triangular R) :
    Oriented R B A (back z) := by
  intro i
  have eq : -(i+1)+1 = -i := by abel
  have c := (o (-(i+1))).reverse tri
  rwa [eq] at c

theorem Oriented.list (o : Oriented R A B z) (tri : Triangular R) (i) :
    ∃ v ∈ A, Corner R v (z (i+1)) (z i) := by
  obtain ⟨v,h,c⟩ := (o i).1
  exact ⟨v,h,Corner.rotate R tri c⟩

theorem Oriented.account (o : Oriented R A B z) (tri : Triangular R)
    (s : Fence H A B z)
    (hx : x ∈ A) (hu : u ∉ A) (hv : v ∉ A) (c : Corner R x v u) :
    ∃ i, z i = u ∧ z (i+1) = v := by
  have pair : H.Adj x v ∧ H.Adj x u := by
    obtain ⟨e,f,_⟩ := c
    exact ⟨e,f⟩
  obtain ⟨e,f⟩ := pair
  obtain ⟨i,rfl⟩ := s.all _ hu (fun b => s.cut hx b f)
  obtain ⟨j,rfl⟩ := s.all _ hv (fun b => s.cut hx b e)
  rcases s.chord i j (across c tri).symm with a|a
  · exact ⟨i,rfl,congrArg z a.symm⟩
  subst i
  obtain ⟨y,h,d⟩ := (o j).2
  have eq : y = x := unique_end d (Corner.rotate R tri c)
  exact (Set.disjoint_left.mp s.apart hx (eq ▸ h)).elim

end
end FourColor.Augment.Local.Port.Dual.Moment.RingCut
