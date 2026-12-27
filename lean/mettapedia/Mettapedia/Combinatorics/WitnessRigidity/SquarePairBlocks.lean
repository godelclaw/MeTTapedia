import Mettapedia.Combinatorics.WitnessRigidity.SquarePairDirect
import Mettapedia.Combinatorics.WitnessRigidity.SquarePairDoubled
import Mettapedia.Combinatorics.WitnessRigidity.SquarePairPrivate

/-!
# Identify the Gram matrix after centering
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SquarePair
open Finset Matrix SubsetTest ResidualKernel
open scoped Classical

variable {K V A D : Type*} [Field K] [Fintype V] [DecidableEq V]
  [CommRing A] [Algebra K A] [Fintype D] [DecidableEq D] {t : ℕ}

abbrev Label (D : Type*) (t : ℕ) := Σ h : Fin (t+1), Slice D h.val
abbrev Part (V : Type*) (H : Label D t) := Slice V (t-H.1.val)

omit [Fintype D] [DecidableEq D] in
theorem label_inj : Function.Injective (fun H : Label D t => H.2.val) := by
  rintro ⟨h,J⟩ ⟨k,G⟩ (e : J.val = G.val)
  have he : h = k := Fin.ext (J.property.symm.trans ((congrArg card e).trans G.property))
  subst k
  rw [show J = G from Subtype.ext e]

noncomputable def block (a : D → V → K) (H : Label D t) :
    Matrix (Part V H) (Part V H) K :=
  (-1 : K)^H.1.val • matrix (t-H.1.val) (twice a H.2)

variable {x : V ⊕ D → A} (hx : Laws K x) (a : D → V → K)

include hx in
theorem entry (n : Fintype.card V = 2*t) (H G : Label D t) (S : Part V H)
    (T : Part V G) (b : K)
    (eq : centered x a H.2.val S.val * centered x a G.2.val T.val *
      (∏ i, form x (systematic a i)) = b • ∏ v, x v) :
    b = blockDiagonal' (block a (t := t)) ⟨H,S⟩ ⟨G,T⟩ := by
  have e := (reduce hx a _ _ _ _ b eq).symm
  apply smul_left_injective K hx.top
  refine e.trans ?_
  dsimp only
  by_cases ne : H = G
  · subst G
    rw [blockDiagonal'_apply_eq,block,Matrix.smul_apply,smul_eq_mul,← mul_assoc,
      diagonal_pair (y := y x) a H.2 (fun i => hx.vanish (.inl i)) n (Nat.le_of_lt_succ H.1.isLt) S T,
      smul_mul_assoc,Fintype.prod_sum_type]
    rfl
  rw [blockDiagonal'_apply_ne _ _ _ ne,different (show H.2.val ≠ G.2.val from fun he => ne (label_inj (a₁ := H) (a₂ := G) he)),zero_mul,mul_zero,
    zero_smul]

include hx in
theorem abstract_lower (n : Fintype.card V = 2*t) :
    (∑ H : Label D t, (matrix (t-H.1.val) (twice a H.2)).rank) ≤
      (matrix t (systematic a)).rank := by
  let w := fun p : (Σ H : Label D t, Part V H) => centered x a p.1.2.val p.2.val
  have dim : Fintype.card (V ⊕ D) = 2*t + Fintype.card D := by rw [Fintype.card_sum,n]
  obtain ⟨P,le,e⟩ := gram hx.vanish dim (systematic a) w (fun p =>
    member hx a p.1.2 (Nat.le_of_lt_succ p.1.1.isLt) p.2)
  have hp : P = blockDiagonal' (block a (t := t)) := by
    ext ⟨H,S⟩ ⟨G,T⟩
    exact entry hx a n H G S T _ (e ⟨H,S⟩ ⟨G,T⟩)
  rw [hp,direct] at le
  refine le_trans (le_of_eq ?_) le
  refine sum_congr rfl fun H _ => ?_
  exact (rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (show (-1 : K)^H.1.val ≠ 0 by simp))).symm

theorem rank_lower (n : Fintype.card V = 2*t) :
    (∑ H : Label D t, (matrix (t-H.1.val) (twice a H.2)).rank) ≤
      (matrix t (systematic a)).rank :=
  abstract_lower (Concrete.laws (K := K) (V := V ⊕ D)) a n

end Mettapedia.Combinatorics.WitnessRigidity.SquarePair
