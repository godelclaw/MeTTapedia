import Mettapedia.Combinatorics.WitnessRigidity.ChoiceIndex
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Adaptive linear broadcasts

The sender chooses the next linear functional from previous answers.
It may compute an arbitrary public result at the end. On a full vector
space, with linear side information and linear demands, freezing the
probes on *any* path gives a valid nonadaptive broadcast. This compares
numbers of probes, irrespective of how much is exposed at the leaves.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Choice.Index
open LinearMap Module
variable {F V Z : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- At most n scalar probes of the source. -/
inductive Reads (F : Type*) [Field F] [Module F V] : ℕ → (V → Z) → Prop
  | leaf (n : ℕ) (z : Z) : Reads F n (fun _ => z)
  | ask {n : ℕ} (a : V →ₗ[F] F) (next : F → V → Z) (t : ∀ b, Reads F n (next b)) :
      Reads F (n+1) (fun v => next (a v) v)

variable {n : ℕ} {f : V → Z}

/-- An affine subspace through every input is contained in its fibre. -/
theorem freeze (t : Reads F n f) (x : V) :
    ∃ B : V →ₗ[F] Fin n → F, ∀ v ∈ B.ker, f (x + v) = f x := by
  induction t with
  | leaf => exact ⟨0,fun _ _ => rfl⟩
  | @ask n a next _ ih =>
    obtain ⟨B,h⟩ := ih (a x)
    let L (i : Fin (n+1)) : V →ₗ[F] F := Fin.cons (α := fun _ : Fin (n+1) => V →ₗ[F] F) a (fun j => (proj j).comp B) i
    refine ⟨LinearMap.pi L,fun v hv => ?_⟩
    have e (i : Fin (n+1)) : L i v = 0 := congrFun (mem_ker.mp hv) i
    have z : a v = 0 := by simpa [L] using e 0
    have m : v ∈ B.ker := by
      apply mem_ker.mpr
      ext i
      simpa [L] using e i.succ
    dsimp only
    rw [map_add,z,add_zero]
    exact h v m

theorem read_all (B : V →ₗ[F] Fin n → F) (g : (Fin n → F) → Z) :
    Reads F n (g ∘ B) := by
  induction n with
  | zero =>
    have e : g ∘ B = fun _ => g 0 := funext fun _ => congrArg g (Subsingleton.elim _ _)
    rw [e]
    exact .leaf _ _
  | succ n ih =>
    let C : V →ₗ[F] Fin n → F := LinearMap.pi fun i => (proj i.succ).comp B
    let next (b : F) (x : V) := g (Fin.cons b (C x))
    have e : g ∘ B = fun x => next (((proj 0).comp B) x) x := by
      ext x
      exact congrArg g (Fin.cons_self_tail (B x)).symm
    rw [e]
    exact .ask _ next (fun b => ih C (fun y => g (Fin.cons b y)))

variable {I : Type*} {S T : I → Type*}
  [∀ i, AddCommGroup (S i)] [∀ i, Module F (S i)]
  [∀ i, AddCommGroup (T i)] [∀ i, Module F (T i)]
  (side : ∀ i, V →ₗ[F] S i) (want : ∀ i, V →ₗ[F] T i)

theorem path (t : Reads F n f)
    (correct : ∀ i, ∃ d : Z → S i → T i, ∀ v, d (f v) (side i v) = want i v)
    (x : V) :
    ∃ B : V →ₗ[F] Fin n → F, decodes side want B ∧ ∀ v ∈ B.ker, f (x + v) = f x := by
  obtain ⟨B,h⟩ := freeze t x
  refine ⟨B,(decoder_iff side want B).mpr ?_,h⟩
  rintro v ⟨i,s,w⟩ m
  obtain ⟨d,r⟩ := correct i
  have e := r (x+v)
  rw [h v m,map_add,s,add_zero,r,map_add] at e
  exact w (add_left_cancel (show want i x + want i v = want i x + 0 by rw [← e,add_zero]))

/-- The worst-case adaptive probe budget has the same threshold as minrank.
The public output is allowed to be any function into a vector of r symbols. -/
theorem adaptive_minrank [FiniteDimensional F V] (n : ℕ) :
    (∃ (r : ℕ) (f : V → Fin r → F), r ≤ n ∧ Reads F r f ∧
      ∀ i, ∃ d : (Fin r → F) → S i → T i, ∀ v, d (f v) (side i v) = want i v) ↔
      ∃ c, finrank F (residual side want c).range ≤ n := by
  rw [← minrank]
  constructor
  · rintro ⟨r,f,l,t,correct⟩
    obtain ⟨B,d,_⟩ := path side want t correct 0
    refine ⟨B.ker,?_,?_⟩
    · rwa [decoder_iff,Submodule.ker_mkQ,← decoder_iff]
    · rw [B.quotKerEquivRange.finrank_eq]
      exact B.range.finrank_le.trans (by simpa [finrank_pi])
  · rintro ⟨K,d,h⟩
    let E := (finBasis F (V ⧸ K)).equivFun
    let A := E.toLinearMap.comp K.mkQ
    refine ⟨_,A,h,read_all A id,?_⟩
    intro i
    obtain ⟨g,e⟩ := d i
    exact ⟨fun z y => g (E.symm z) y,fun v => by simpa [A] using e v⟩

end Mettapedia.Combinatorics.WitnessRigidity.Choice.Index
