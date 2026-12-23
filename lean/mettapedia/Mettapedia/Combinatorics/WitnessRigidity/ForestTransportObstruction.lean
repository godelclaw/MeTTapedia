import Mettapedia.Combinatorics.WitnessRigidity.ForestTransportContrast

/-!
# Small populations cannot approximate three or more observations arbitrarily well
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
open Finset JointTest TreeTransport UniformTransport
open scoped Classical


theorem obstruction (I : Type) [Fintype I] (hk : 1 < Fintype.card I) (M : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (σ : Palette I X),
      saving (views σ) (side X false) (side X true) = (Fintype.card I : ℝ) - 1 ∧
      ∀ m, 0 < m → m ≤ M → ∀ p q, Law p → Law q →
        min (live p).card (live q).card ≤ m →
        (Fintype.card I : ℝ) * saving (views σ) p q ≤
          (Fintype.card I - 1 : ℝ) * (2 - 1 / m) := by
  obtain ⟨X,hX,hx,σ,h⟩ := arbitrarily_high I (2 + Fintype.card I * M)
  let _ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
  refine ⟨X,hX,hx,σ,exact_full h (by omega) hk,?_⟩
  intro m hm he p q hp hq hs
  exact common_bound hm (fun s hu => h s (hu.trans ((Nat.mul_le_mul_left _ he).trans
    (Nat.le_add_left _ _)))) hp hq hs

theorem three (M : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (σ : Palette (Fin 3) X),
      saving (views σ) (side X false) (side X true) = 2 ∧
      ∀ p q, Law p → Law q → min (live p).card (live q).card ≤ M →
        saving (views σ) p q < 4/3 := by
  obtain ⟨X,hX,hx,σ,hh,hl⟩ := obstruction (Fin 3) (by simp) (M+1)
  norm_num at hh
  refine ⟨X,hX,hx,σ,hh,?_⟩
  intro p q hp hq hs
  have he := hl _ (Nat.succ_pos M) le_rfl p q hp hq (hs.trans (Nat.le_succ M))
  norm_num at he
  linarith [show (0:ℝ) < ((M:ℝ)+1)⁻¹ by positivity]

end Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
