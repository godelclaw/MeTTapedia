import Mettapedia.Combinatorics.WitnessRigidity.SquarePairGeneric

/-!
# From a list of small doubled-row tests to one large border obstruction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SquarePair
open Finset Matrix SubsetTest ResidualKernel
open scoped Classical

variable {K V A D : Type*} [Field K] [Fintype V] [DecidableEq V]
  [CommRing A] [Algebra K A] [Fintype D] [DecidableEq D] {t : ℕ}

open EdgeRank TestTensor Equiv
variable {W : Type} [Fintype W] {n s b : ℕ}

theorem relabel (e : V ≃ Fin n) (w : W → W → Perm V → K)
    (low : s ≤ (linear w (signValue K)).rank)
    (high : ∀ a : V → V → K, (linear w (product a)).rank ≤ b) : Has K n s b := by
  let u := fun i j (p : Perm (Fin n)) => w i j (e.permCongr.symm p)
  have change (f : Perm (Fin n) → K) : linear u f = linear w (f ∘ e.permCongr) := by
    ext i j
    rw [linear,linear,of_apply,of_apply,← e.permCongr.sum_comp]
    simp only [u,Equiv.symm_apply_apply,Function.comp_apply]
  refine ⟨_,inferInstance,u,?_,?_⟩
  · have eq : signValue K ∘ e.permCongr = signValue K := by
      funext p
      simp [signValue,Perm.sign_permCongr]
    rwa [change,eq]
  intro a
  have eq : product a ∘ e.permCongr = product (fun i j => a (e i) (e j)) := by
    funext p
    rw [Function.comp_apply,product,product,← e.prod_comp]
    simp
  rw [change,eq]
  apply high

theorem test {Y : Type} [Fintype Y] [DecidableEq Y] {r : ℕ → ℕ}
    (m : Fintype.card Y = 2*t) (p : Profile K Y t r) (d : ℕ) :
    Has (FieldOf K (Fin d) Y) (2*t+d) (total t d r) ((2*t).choose t) := by
  let F := FieldOf K (Fin d) Y
  let e : Frame (Y ⊕ Fin d) t d := Fintype.equivOfCardEq (by simp [Pair,m,two_mul])
  let B := systematic (generic K (D := Fin d) (V := Y))
  let v : Y ⊕ Fin d ≃ Fin (2*t+d) := Fintype.equivOfCardEq (by simp [m])
  refine relabel v (fun I J q => weight e F I J q * product (pad e B) q) ?_ (weighted e (pad e B))
  rw [identification]
  simpa only [Fintype.card_fin] using cumulative (Fin d) m p

theorem empty (m : Fintype.card V = 2*t) (a : Fin 0 → V → K) :
    (matrix t (twiceRows a)).rank = (2*t).choose t := by
  have eq : matrix t (twiceRows a) = apart K V t := by
    ext I J
    simp [matrix,Allowed,apart,Function.injective_of_subsingleton]
  rw [eq,rank_apart,m]
  intro j hj
  rw [m,show 2*t - t - j = t-j by omega,Nat.choose_self,Nat.cast_one]
  exact one_ne_zero

end Mettapedia.Combinatorics.WitnessRigidity.SquarePair
