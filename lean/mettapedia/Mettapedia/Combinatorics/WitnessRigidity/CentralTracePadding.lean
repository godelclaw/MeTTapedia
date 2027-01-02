import Mettapedia.Combinatorics.WitnessRigidity.CentralTraceSharp

/-!
# Embedding a layered program in a square product

Padding unused coordinates by zero always works, including when
a layer is empty. The total vertex count bounds every layer width.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
open Finset Matrix PrefixRank BezoutWidth
open scoped Classical

variable {E F R : Type*} [CommRing R] {n a b s t i j : ℕ}

def pad (M : Matrix (Fin a) (Fin b) R) (s : ℕ) :
    Matrix (Fin s) (Fin s) R :=
  Matrix.of fun i j =>
    if h : i.val < a ∧ j.val < b then M ⟨i.val,h.1⟩ ⟨j.val,h.2⟩ else 0

theorem pad_apply (M : Matrix (Fin a) (Fin b) R) (N : Matrix (Fin s) (Fin s) R)
    (l : a ≤ s) (r : b ≤ s) (i : Fin a) (k : Fin s) :
    (pad M s * N) (i.castLE l) k = ∑ j, M i j * N (j.castLE r) k := by
  rw [Matrix.mul_apply]
  symm
  apply Fintype.sum_of_injective (Fin.castLE r) (Fin.castLE_injective r)
  · intro j missing
    have e : ¬ j.val < b := fun h => missing ⟨⟨j.val,h⟩,rfl⟩
    simp [pad,e]
  · intro j
    simp [pad]

theorem padded {f : Fin a → Word E n → R} (p : Layered f t) (h : t ≤ s)
    (k : Fin s) (hk : k.val = 0) :
    ∃ M : Layers E R n s, ∀ i x, f i x = run M x (i.castLE ((layered_cost p).trans h)) k := by
  induction p with
  | stop =>
    refine ⟨fun _ _ => 1,?_⟩
    intro i x
    have e : i.castLE (show 1 ≤ s from h) = k := Fin.ext (by simp [hk])
    simp [run,e]
  | @step n a b t f g M next eq ih =>
    have ht : t ≤ s := by omega
    obtain ⟨P,hP⟩ := ih ht
    let N (x : E) := pad (M x) s
    refine ⟨Fin.cons (α := fun _ => E → Matrix (Fin s) (Fin s) R) N P,?_⟩
    intro i x
    have e := eq i (x 0) (Fin.tail x)
    rw [PrefixRank.cons,Fin.cons_self_tail] at e
    rw [e]
    simp only [run,List.ofFn_succ,List.prod_cons,Fin.cons_zero,Fin.cons_succ,N,
      pad_apply (r := (layered_cost next).trans ht),hP,Fin.tail]

theorem square {f : Word E n → R} (p : Produces f s) : Realizes f s := by
  have pos := layered_cost p
  let k : Fin s := ⟨0,pos⟩
  obtain ⟨M,hM⟩ := padded p le_rfl k rfl
  exact ⟨M,k,k,hM 0⟩

end Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
