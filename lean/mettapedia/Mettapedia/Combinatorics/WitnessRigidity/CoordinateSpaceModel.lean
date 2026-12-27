import Mettapedia.Combinatorics.WitnessRigidity.CoordinateSpaceCopies

/-!
# Subtracting the copied row realizes coordinate basis vectors
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CoordinateSpace
open Finset Matrix MvPolynomial PrimitiveRows WideMinors GenericCompletion AssignmentTrace BinaryRealization LaminarMinors
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable {s : Finset (Fin r)} {h : Fin r} {k : s → J} [Field K] {D : Table r J K}

noncomputable def scale (K : Type*) [Field K] (h : Fin r) (k : s → J) (i : Fin r) :
    Poly (Labels r J) K :=
  if hi : i ∈ s then 1 - X (h,some (k ⟨i,hi⟩)) else 1

theorem scale_ne (K : Type*) [Field K] (h : Fin r) (k : s → J) (i : Fin r) :
    scale K h k i ≠ 0 := by
  intro zero
  have eq := congrArg (eval (fun _ : Labels r J => (0 : K))) zero
  by_cases hi : i ∈ s <;> simp [scale,hi] at eq

variable [Fintype J]

theorem subtract (out : h ∉ s) (k : s → J)
    (basis : ∀ i : s, ∀ l, D i.val l = if l = k i then 1 else 0) :
    Shear (board K (copies s h k)) (hybrid s D) h
      (fun i => if i ∈ s then 1 else 0) (scale K h k) := by
  intro i
  funext l
  by_cases hi : i ∈ s
  · have eq : D i l = if l = k ⟨i,hi⟩ then 1 else 0 := basis ⟨i,hi⟩ l
    by_cases hl : l = k ⟨i,hi⟩
    · subst l; simp [CoordinateSpace.entry,source,hybrid,scale,out,hi,eq]
    simp [CoordinateSpace.entry,source,hybrid,scale,out,hi,eq,hl]
  simp [CoordinateSpace.entry,source,hybrid,scale,hi]

theorem optimal {A : Table r J (Poly (Labels r J) K)}
    (wide : r < Fintype.card J) (large : Large A)
    (big : Large (hybrid s D)) (sub : Within (hybrid s D) A) :
    Optimal (Submodule.span K (Set.range fun i : s => D i.val)) A := by
  have prim := GenericCompletion.primitive wide big
  obtain ⟨d,eq⟩ := prim.multiple (q := minors A) big fun i j => by
    rw [mul_comm,mul_comm (minors A j)]
    exact sub.cross large big j i
  have hd : Content (minors A) d := by
    refine ⟨fun i => ⟨_,eq i⟩,fun g div => prim.cancel ?_⟩
    exact fun i => (eq i) ▸ div i
  rw [← GenericCompletion.span wide big]
  refine ⟨large,Submodule.ext (fun _ => sub.same large big),fun j hj _ _ gp e => ?_⟩
  rw [quotient_size large hd eq gp e,exact_count wide big hj]

end Mettapedia.Combinatorics.WitnessRigidity.CoordinateSpace
