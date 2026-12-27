import Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRowsShear
import Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRowsVariables

/-!
# Specialization and row directions

The row direction can depend on the variable, and each row can move
by its own polynomial multiple of that direction.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRows
open Finset Matrix MvPolynomial
open scoped Classical

variable {r : ℕ} {σ K R S J : Type*}

variable [Field K]

def Constant (x : J → Poly σ K) := ∃ v : J → K, x = C ∘ v

theorem Constant.fixed {x : J → Poly σ K} (h : Constant x) (e : σ) :
    suppress e ∘ x = x := by
  obtain ⟨v,rfl⟩ := h
  ext j
  simp

theorem single_constant (j : Fin (r+1)) :
    Constant (Pi.single j (1 : Poly σ K)) := by
  refine ⟨Pi.single j 1, ?_⟩
  ext k
  by_cases eq : k = j <;> simp [eq]

theorem border_map [CommRing R] [CommRing S] (A : ArrayM r R) (x : Row r R) (f : R →+* S) :
    f (border A x).det = (border (A.map f) (f ∘ x)).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  ext i j
  cases i using Fin.cases <;> simp

variable {A : ArrayM r (Poly σ K)} {v : Row r (Poly σ K)} {e : σ}

def Moves (A : Matrix (Fin r) J (Poly σ K)) (e : σ) (v : J → Poly σ K) :=
  ∀ i, ∃ c : Poly σ K, (A.map (suppress e)) i = A i + c • v

def Directions (A : Matrix (Fin r) J (Poly σ K)) :=
  ∀ e : σ, ∃ v, Constant v ∧ Moves A e v

theorem Moves.invariant (move : Moves A e v) (hv : Constant v) :
    suppress e (border A v).det = (border A v).det := by
  rw [border_map,hv.fixed e]
  exact along_test v move

theorem Moves.fixed_cof (move : Moves A e v) (s : Finset (Fin r))
    (given : ∀ i ∉ s, Constant (A i))
    (stop : ∀ i ∈ s, ¬Full (A.updateRow i v)) (j : Fin (r+1)) :
    suppress e (cof A j) = cof A j := by
  rw [← read_cof, border_map, (single_constant j).fixed e]
  exact along_blocked v s (fun i hi => ((given i hi).fixed e).symm) move stop _

theorem divides_border [CommRing R] {M : ArrayM r R} {g : R}
    (div : ∀ j, g ∣ cof M j) (v : Row r R) : g ∣ (border M v).det := by
  rw [evaluate, dotProduct]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (div j) _

end Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRows
