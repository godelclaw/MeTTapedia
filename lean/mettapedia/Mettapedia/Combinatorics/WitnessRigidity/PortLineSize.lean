import Mettapedia.Combinatorics.WitnessRigidity.TripleList
import Mettapedia.Combinatorics.WitnessRigidity.PortLineBounds

/-!
# Polynomial menus at the exact bit length of the physical code
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PortLine
open Finset CrossRead SkipLaw SkipTrace SkipEdge SkipLoad RereadGap TripleCNF
open scoped Classical

noncomputable section

open scoped BigOperators

def length (v : ℕ) := (1 + 4129*v) * 3 * (Nat.clog 2 (1 + 1120*v) + 1)

theorem bits (I : Type) [Fintype I] :
    size (Site I 100) (Fields I) = length (Fintype.card I) := by
  rw [size_eq,fields,sites,length]

def start (d : ℕ) := 40402 + onset 768000 (4*(d+1))

theorem power (I : Type) [Fintype I] {d : ℕ} (hn : start d ≤ Fintype.card I) :
    40401 * (length (Fintype.card I))^d < 2^level (Fintype.card I) := by
  unfold start at hn
  have hl : 40401 < length (Fintype.card I) := by
    unfold length
    have hu := Nat.le_mul_of_pos_right ((1+4129*Fintype.card I)*3)
      (Nat.succ_pos (Nat.clog 2 (1+1120*Fintype.card I)))
    exact lt_of_lt_of_le (by omega) hu
  have hp := Nat.mul_lt_mul_of_pos_right hl (pow_pos (show 0 < _ from
    (by decide : 0 < 40401).trans hl) d)
  rw [← pow_succ'] at hp
  refine hp.trans_le ?_
  rw [← bits]
  exact poly_size (c := 4130) (by rw [sites];omega) (by rw [fields];omega)
    (by omega) (by decide) (by omega)

theorem menus (I : Type) [Fintype I] (hn : 64 ≤ Fintype.card I) :
    HasMenu (models (Y := Site I 100) (J := Fields I)) ∧
    HasMenu (view (fun z : Bits (Site I 100) => fun p : I × Addr => data z p.1 p.2)
      (J := Fields I)) := by
  have hy : 64 ≤ Fintype.card (Site I 100) := by rw [sites];omega
  have hj : Fintype.card (Site I 100) ≤ Fintype.card (Fields I) := by
    rw [sites,fields];omega
  refine ⟨has_menu _ hy hj le_rfl,has_menu _ hy hj ?_⟩
  rw [Fintype.card_prod,sites,addr_card]
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.PortLine
