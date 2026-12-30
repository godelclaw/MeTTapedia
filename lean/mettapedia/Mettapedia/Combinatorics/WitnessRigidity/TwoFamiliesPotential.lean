import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesMove

/-!
# Reducing the sum of squared degrees by one exchange
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

namespace Balance

variable {x y z : J} {Z : I → Finset J}

variable [Fintype I] [Fintype J]

def energy (Z : I → Finset J) := ∑ x, (columnsToRows Z x).card ^ 2

def rest (Z : I → Finset J) (x y : J) :=
  ∑ z ∈ (univ.erase x).erase y, (columnsToRows Z z).card ^ 2

theorem energy_eq (Z : I → Finset J) (hx : y ≠ x) :
    energy Z = rest Z x y + (columnsToRows Z y).card ^ 2 + (columnsToRows Z x).card ^ 2 := by
  let f := fun z => (columnsToRows Z z).card ^ 2
  have hh : y ∈ univ.erase x := mem_erase.mpr ⟨hx,mem_univ _⟩
  exact ((congrArg (· + f x) (sum_erase_add _ f hh)).trans
    (sum_erase_add _ f (mem_univ _))).symm

theorem rest_eq (Z : I → Finset J) (x y : J) (i : I) :
    rest (move Z i x y) x y = rest Z x y := by
  apply sum_congr rfl
  intro z hz
  obtain ⟨hy,hz⟩ := mem_erase.mp hz
  rw [others Z i (mem_erase.mp hz).1 hy]

theorem fresh_improves (h : Fresh Z x y i)
    (hd : (columnsToRows Z y).card + 1 < (columnsToRows Z x).card) :
    energy (move Z i x y) < energy Z := by
  have hy : y ≠ x := fun he => h.second (he.symm ▸ h.first)
  have he := card_erase_add_one (binary_entry.mpr h.first)
  rw [energy_eq _ hy,energy_eq Z hy,h.less,h.more,
    card_insert_of_notMem (mt binary_entry.mp h.second),rest_eq]
  rw [← he] at hd ⊢
  nlinarith

end Balance

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
