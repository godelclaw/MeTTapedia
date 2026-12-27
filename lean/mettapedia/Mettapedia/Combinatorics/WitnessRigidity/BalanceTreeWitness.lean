import Mettapedia.Combinatorics.WitnessRigidity.BalanceTreeSchedule

/-!
# An indicator with a single measured change and a large orbit boundary
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
open Finset JointTest FairCube
open scoped Classical

variable {I : Type*}

noncomputable section

variable {J : Type*} [Fintype I] [Fintype J] {w : Table I} {R : Schedule I J}

theorem cell_formula (z : Site I) :
    cell color z = univ.image (fun x => (x,diff x (color z))) := by
  ext ⟨x,y⟩
  simp only [cell,mem_filter,mem_univ,true_and,mem_image,Prod.mk.injEq,exists_eq_left]
  change diff x y = color z ↔ diff x (color z) = y
  exact ⟨fun h => by rw [← h,cancel],fun h => by rw [← h,cancel]⟩

theorem cell_size (z : Site I) : (cell color z).card = Fintype.card (Vec I) := by
  rw [cell_formula,card_image_of_injective,card_univ]
  exact fun _ _ h => congrArg Prod.fst h

theorem large (h : Detects (gradients R)) (hn : Fintype.card J = Fintype.card (Window I) * 2)
    (hp : 1 < Fintype.card (Vec I)) :
    ∃ e s, Cut R.start R.finish color e s ∧
      Fintype.card (Vec I) - 1 ≤ Fintype.card I * s.card := by
  have hs := independent h hn
  have hl : Fintype.card J < Fintype.card (Site I) := by
    rw [Fintype.card_prod,← square,hn]
    omega
  have hd : ∀ x, (incident R.start R.finish x).card ≤ Fintype.card I := by
    apply degree hs R.dir move (fun _ => rfl)
    intro e
    simp [move,Schedule.finish,twice]
  exact separator R.internal (complete h) hs hl hd cell_size hp

def mark (s : Finset (Site I)) : Table I := fun x y => if (x,y) ∈ s then 1 else 0
def cost (R : Schedule I J) (w : Table I) := ∑ e, |gradients R w e|

variable {e : J} {s : Finset (Site I)}

theorem Cut.cost_one (h : Cut R.start R.finish color e s) : cost R (mark s) = 1 := by
  have he (j : J) : |gradients R (mark s) j| = if j = e then 1 else 0 := by
    change |(if R.start j ∈ s then (1:ℝ) else 0) -
      (if R.finish j ∈ s then 1 else 0)| = _
    by_cases hj : j = e
    · subst j
      have hh := h.separates
      split_ifs <;> first | norm_num;done | grind
    simp [h.agrees j hj,hj]
  simp [cost,he]

end

end Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
