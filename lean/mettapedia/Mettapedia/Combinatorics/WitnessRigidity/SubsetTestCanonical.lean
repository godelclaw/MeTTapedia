import Mettapedia.Combinatorics.WitnessRigidity.SubsetTestStack

/-!
# Only unordered choices among the first 2t basis columns survive
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SubsetTest
open Matrix Finset EdgeRank Equiv
open scoped Classical

variable {K V : Type*} [Field K] [Fintype V] [DecidableEq V] {t d : ℕ}
open Sum
variable (e : Frame V t d)

omit [Fintype V] [DecidableEq V] in
theorem sorted (x : Fin t → V) (inj : Function.Injective x) :
    ∃ (I : Slice V t) (p : Perm (Fin t)), x = pick I ∘ p := by
  let I : Slice V t :=
    ⟨univ.image x,by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]⟩
  have mem (i : Fin t) : x i ∈ I.val := mem_image_of_mem x (mem_univ i)
  choose p hp using fun i => pick_surj (I := I) (mem i)
  have pinj : Function.Injective p := by
    intro i j h
    apply inj
    rw [← hp i,← hp j,h]
  exact ⟨I,Equiv.ofBijective p (Finite.injective_iff_bijective.mp pinj),
    funext fun i => (hp i).symm⟩

def shuffle (p : Perm (Fin t)) : Perm V :=
  e.permCongr (Equiv.sumCongr (Equiv.sumCongr p (Equiv.refl _)) (Equiv.refl _))

theorem reorder (p : Perm (Fin t)) (F G : Fin t → V → K) (D : Fin d → V → K) :
    (stack e (F ∘ p) G D).det = signValue K (shuffle e p) * (stack e F G D).det := by
  have eq : stack e (F ∘ p) G D = (stack e F G D).submatrix id (shuffle e p) := by
    ext x y
    obtain ⟨i,rfl⟩ := e.surjective y
    rcases i with (i|i)|i <;> simp [shuffle]
  rw [eq,det_permute']
  rfl

variable (B : Matrix V V K) (G : Fin t → V → K) (D : Fin d → V → K)
  (v : Fin t → V)

theorem distinct (nz : (stack e (takeCols B v) G D).det ≠ 0) : Function.Injective v := by
  intro i j eq
  by_contra ne
  apply nz
  have dis : e (inl (inl i)) ≠ e (inl (inl j)) := by simpa using ne
  exact det_zero_of_column_eq dis fun x => by simp [takeCols,eq]

theorem active (fixed : ∀ i x, B x (e (inr i)) = D i x)
    (nz : (stack e (takeCols B v) G D).det ≠ 0) :
    ∃ (I : Slice (Pair t) t) (p : Perm (Fin t)), v = (fun i => e (inl (pick I i))) ∘ p := by
  have avoid (i : Fin t) : ∃ a : Pair t, v i = e (inl a) := by
    obtain ⟨a,ha⟩ := e.surjective (v i)
    cases a with
    | inl a => exact ⟨a,ha.symm⟩
    | inr j =>
      have dis : e (inl (inl i)) ≠ e (inr j) := by simp
      exact False.elim (nz (det_zero_of_column_eq dis fun x => by
        simp [takeCols,← ha,fixed]))
  choose a ha using avoid
  have ainj : Function.Injective a := fun i j h =>
    distinct e B G D v nz ((ha i).trans (by rw [h,ha j]))
  obtain ⟨I,p,eq⟩ := sorted a ainj
  exact ⟨I,p,funext fun i => (ha i).trans (by rw [eq];rfl)⟩

end Mettapedia.Combinatorics.WitnessRigidity.SubsetTest
