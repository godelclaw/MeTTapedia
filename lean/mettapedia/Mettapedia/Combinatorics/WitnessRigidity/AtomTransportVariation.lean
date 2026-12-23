import Mettapedia.Combinatorics.WitnessRigidity.LayerTransportCells
import Mettapedia.Combinatorics.WitnessRigidity.ObservationLawVariation

/-!
# Laws of readings control sums of absolute discrepancies
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.AtomTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport ObservationLaw LayerTransport
open scoped Classical


variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : X → ℝ} {q : Y → ℝ}

theorem variation_le (hp : Law p) (hq : Law q) (f : X → Z) (g : Y → Z) :
    ∑ z, |mass p f z - mass q g z| ≤ 2 * value p q (miss f g) := by
  obtain ⟨π,hπ,he⟩ := attained hp hq (miss f g)
  rw [← variation hp hq,← he]
  have hh : Function.uncurry (miss f g) = bit (fun z => f z.1 ≠ g z.2) := by
    ext z
    simp [bit,miss,Function.uncurry]
  rw [cost,hh]
  exact mul_le_mul_of_nonneg_left (gap_lower hπ f g) (by norm_num)

variable {n : ℕ}

def shiftErr (p q : World n → ℝ) (i : Fin 3) (l : Level n) (x : Fin 3) :=
  |change p q l false (x-i) + change p q l true x|

def linkErr (p q : World n → ℝ) (i : Fin n) (b : Bool) :=
  |change p q i.castSucc b 0 + change p q i.castSucc b 1 + change p q i.succ (!b) 2|

variable {p q : World n → ℝ}

theorem shift_bound (hp : Law p) (hq : Law q) (i : Fin 3) :
    (∑ l, ∑ x, shiftErr p q i l x) ≤ 2 * value p q (miss (shift i) (shift i)) := by
  apply le_trans _ (variation_le hp hq (shift i) (shift i))
  rw [Fintype.sum_prod_type]
  apply le_of_eq
  exact sum_congr rfl fun l _ => sum_congr rfl fun x _ => by
    rw [shift_mass,shift_mass,shiftErr,change,change]
    congr 1
    ring

theorem link_bound (hp : Law p) (hq : Law q) :
    (∑ i, ∑ b, linkErr p q i b) ≤ 2 * value p q (miss link link) := by
  apply le_trans _ (variation_le hp hq link link)
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  apply le_add_of_le_of_nonneg _ (sum_nonneg fun _ _ => abs_nonneg _)
  apply le_of_eq
  exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => by
    rw [link_mass,link_mass,linkErr,change,change,change]
    congr 1
    ring

end Mettapedia.Combinatorics.WitnessRigidity.AtomTransport
