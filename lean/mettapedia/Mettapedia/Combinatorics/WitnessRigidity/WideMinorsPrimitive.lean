import Mettapedia.Combinatorics.WitnessRigidity.WideMinorsReplace
import Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRowsContent

/-!
# Removing a common factor by simultaneous row exchange

A variable in a putative common divisor forces the associated row
direction to pass every cofactor test, including those on singular
subarrays.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WideMinors
open Finset Matrix MvPolynomial
open scoped Classical

variable {r : ℕ} {σ K R S I J : Type*}

open PrimitiveRows

variable [Field K] {A B : Table r J (Poly σ K)} {s : Finset (Fin r)}
  {e : σ} {v : J → Poly σ K}

theorem restrict_move (h : Moves B e v) (c : I → J) :
    Moves (B.submatrix id c) e (v ∘ c) := by
  intro i
  obtain ⟨d,hd⟩ := h i
  exact ⟨d,funext (fun j => congrFun hd (c j))⟩

theorem divisor_direction {g : Poly σ K} (mem : e ∈ g.vars)
    (div : ∀ j, g ∣ minors B j) (con : Constant v) (move : Moves B e v) :
    Member B v := by
  intro c
  have const : Constant (v ∘ c) := by
    obtain ⟨w,rfl⟩ := con
    exact ⟨w ∘ c,rfl⟩
  have divides : ∀ j, g ∣ cof (B.submatrix id c) j :=
    fun j => dvd_mul_of_dvd_right (div (c ∘ j.succAbove)) _
  rw [← evaluate]
  exact fixed_zero mem (divides_border divides _) ((restrict_move move c).invariant const)

theorem Closed.fixed (closed : Closed A s B) (h : Frame A s B)
    (mem : Member A v) (con : Constant v) (move : Moves B e v) (c : Fin r → J) :
    suppress e (minors B c) = minors B c := by
  rw [map_minors,minors,minors,submatrix_map]
  apply unchanged _ _ (v ∘ c) sᶜ
  · intro i hi
    have fix := (h.fixed i (by simpa using hi)).fixed e
    exact funext fun j => (congrFun fix (c j)).symm
  · exact fun i _ => restrict_move move c i
  · intro i hi
    rw [← slice_update]
    by_contra ne
    exact closed v con mem i (mem_compl.mp hi) ⟨c,ne⟩

theorem Closed.primitive (closed : Closed A s B) (big : Large A)
    (h : Frame A s B) (dirs : Directions A) : Primitive (minors B) := by
  intro g div
  by_contra nu
  obtain ⟨j,hj⟩ := h.full
  obtain ⟨e,mem⟩ := uses_variable (ne_zero_of_dvd_ne_zero hj (div j)) nu
  obtain ⟨v,hv,move⟩ := dirs e
  have shift := h.moves move
  have test := (h.sub.same big h.full).mpr (divisor_direction mem div hv shift)
  exact hj (fixed_zero mem (div j) (closed.fixed h test hv shift j))

end Mettapedia.Combinatorics.WitnessRigidity.WideMinors
