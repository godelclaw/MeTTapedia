import Mettapedia.Combinatorics.WitnessRigidity.IsolationList
import Mettapedia.Combinatorics.WitnessRigidity.TriplePolynomial

/-!
# Small valid lists for all satisfiable grids of the given dimensions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TripleCNF
open Finset CrossRead ProbeProjection SkipLaw Isolation
open scoped Classical

noncomputable section

variable {Y J Z : Type} [Fintype Y] [Fintype J] [Fintype Z]

theorem menu_bound (hl : 64 ≤ Fintype.card Y)
    (hj : Fintype.card Y ≤ Fintype.card J) (hz : Fintype.card Z ≤ Fintype.card Y) :
    Fintype.card (Menu (Fintype.card Z) (size Y J)) ≤ size Y J ^ 2 := by
  have hc : 5 < Nat.clog 2 (Fintype.card Y) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by norm_num; omega)
  have he : 16 * (Fintype.card Z+2) ≤ size Y J := by
    rw [size_eq]
    exact le_trans (by omega) (Nat.mul_le_mul_left _ (show 7 ≤ Nat.clog 2 (Fintype.card Y) + 1
      by omega))
  simp only [Menu,Fintype.card_prod,Fintype.card_fin,sq]
  calc
    _ ≤ (Fintype.card Z+2) * (8 * (2 * size Y J)) := by gcongr; omega
    _ = 16 * (Fintype.card Z+2) * size Y J := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ he

theorem grid_count (Y J : Type) [Fintype Y] [Fintype J] :
    Fintype.card (Grid Y J) ≤ 2^size Y J := by
  obtain ⟨e⟩ := names Y
  apply (Fintype.card_le_of_injective _ (pack_injective (J := J) e)).trans
  simp [size,Bits]

def HasMenu (R : Grid Y J → Bits Z → Prop) :=
  Fintype.card (Menu (Fintype.card Z) (size Y J)) ≤ size Y J ^ 2 ∧
  ∃ F : Menu (Fintype.card Z) (size Y J) → Finset (Bits Z),
    (∀ k, Affine (F k)) ∧ Valid R F

theorem has_menu (R : Grid Y J → Bits Z → Prop) (hl : 64 ≤ Fintype.card Y)
    (hj : Fintype.card Y ≤ Fintype.card J) (hz : Fintype.card Z ≤ Fintype.card Y) :
    HasMenu R := ⟨menu_bound hl hj hz,universal (grid_count Y J) R⟩

theorem both_menus {I : Type} [Fintype I] {G : I → I → Prop}
    (hi : 64 ≤ Fintype.card I) (ha : (arcs G).card ≤ 100 * Fintype.card I) (r : ℕ) :
    HasMenu (models (Y := Full G r (200*r)) (J := Rows I (200*r))) ∧
    HasMenu (view (raw (V := EdgeBit G r) (I := I) (m := 200*r)) (J := Rows I (200*r))) := by
  have hv := var_large hi G r (200*r)
  have hj := var_rows ha r
  refine ⟨has_menu _ hv hj le_rfl,has_menu _ hv hj ?_⟩
  simp only [Var,Fintype.card_option,Fintype.card_sum]
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.TripleCNF
