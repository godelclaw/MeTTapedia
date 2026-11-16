import MettapediaFourColor.IndexedTriangularDisk
import MettapediaFourColor.CylinderFaceDarts

/-!
# Vertices of a band with arbitrary geometric disk caps

All vertices of each original cap are retained. The two extreme rows
are its indexed boundary vertices; only the strictly intermediate rows
are new vertices. Distinct rows and columns have distinct native labels.
-/
namespace FourColor.CappedBand
open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open IndexedTriangularDisk CylinderDarts

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} {V E : Bool → Type*}
  [∀ side, Fintype (V side)] [∀ side, DecidableEq (V side)]
  [∀ side, Fintype (E side)] [∀ side, DecidableEq (E side)]
  (c : Perm I) (R : ∀ side, RotationSystem (V side) (E side))

def capStep (side : Bool) : Perm I := if side then c.symm else c

variable (caps : ∀ side, Cap (R side) (capStep c side))

abbrev Vertex (k : ℕ) (V : Bool → Type*) (I : Type*) :=
  (Σ side, V side) ⊕ (Fin k × I)

def rowVertex (k : ℕ) (r : Row k) (i : I) : Vertex k V I :=
  if zero : r.val = 0 then .inl ⟨false,(caps false).port i⟩
  else if last : r.val = k+1 then .inl ⟨true,(caps true).port i⟩
  else .inr (⟨r.val-1,by have bound := r.isLt; omega⟩,i)

@[simp] theorem row_first (k : ℕ) (i : I) :
    rowVertex c R caps k 0 i = .inl ⟨false,(caps false).port i⟩ := by
  simp only [rowVertex,Fin.val_zero,dite_eq_left]

@[simp] theorem row_last (k : ℕ) (i : I) :
    rowVertex c R caps k (Fin.last (k+1)) i = .inl ⟨true,(caps true).port i⟩ := by
  simp [rowVertex,show k+1 ≠ 0 by omega]

def rowRead [Nonempty I] (k : ℕ) : Vertex k V I → Row k × I
  | .inl ⟨false,v⟩ => (0,Function.invFun (caps false).port v)
  | .inl ⟨true,v⟩ => (Fin.last (k+1),Function.invFun (caps true).port v)
  | .inr (r,i) => (⟨r.val+1,by have bound := r.isLt; omega⟩,i)

theorem row_read [Nonempty I] (k : ℕ) (r : Row k) (i : I) :
    rowRead c R caps k (rowVertex c R caps k r i) = (r,i) := by
  by_cases zero : r.val = 0
  · have same : r = 0 := Fin.ext zero
    subst r
    rw [row_first]
    exact Prod.ext rfl (Function.leftInverse_invFun (caps false).port.injective i)
  · by_cases last : r.val = k+1
    · have same : r = Fin.last (k+1) := Fin.ext last
      subst r
      rw [row_last]
      exact Prod.ext rfl (Function.leftInverse_invFun (caps true).port.injective i)
    · simp only [rowVertex,dite_eq_right zero,dite_eq_right last,rowRead]
      apply Prod.ext
      · apply Fin.ext
        change r.val-1+1 = r.val
        omega
      · rfl

theorem row_injective [Nonempty I] (k : ℕ) :
    Function.Injective (fun v : Row k × I => rowVertex c R caps k v.1 v.2) := by
  intro a b same
  have value := congrArg (rowRead c R caps k) same
  simpa only [row_read] using value

end
end FourColor.CappedBand
