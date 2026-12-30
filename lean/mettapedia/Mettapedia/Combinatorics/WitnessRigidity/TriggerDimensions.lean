import Mettapedia.Combinatorics.WitnessRigidity.TriggerRates

/-!
# Physical costs and availability of valid menus for local tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead Isolation FiberLift SkipLaw ProbeProjection FiberReserve FiberCorner SkipProgram Replication PrefixFormula PrefixFormula.Scale ProbeProjection.Rows SkipHosts
open scoped Classical

noncomputable section

abbrev Labels (v : ℕ) := Fin (100*v)

def arity (v r : ℕ) := 100*v*r

def symbols (v r : ℕ) := Trigger.budget v (arity v r) r

abbrev Fields (v r : ℕ) := Fin (height (arity v r) + 1)

abbrev Names (v r : ℕ) := Tag (Site (Labels v) r) ↪ Bits (Fields v r)

abbrev Physical (v r : ℕ) := Address (symbols v r) (Fields v r)

def physical (v r : ℕ) := symbols v r * (height (arity v r) + 2)

variable {v r : ℕ}

theorem sites (v r : ℕ) : Fintype.card (Site (Labels v) r) = arity v r := by
  simp [Site,Labels,arity]

theorem fields (v r : ℕ) : Fintype.card (Physical v r) = physical v r := by
  simp [Physical,Address,Fields,physical,Fintype.card_option]

theorem dimensions (hv : 0 < v) (hr : 0 < r) :
    64 ≤ arity v r ∧ Nonempty (Names v r) ∧
      physical v r ≤ 8*arity v r*(height (arity v r)+2) ∧
      16*(arity v r+2) ≤ physical v r := by
  have hn : 100*v ≤ arity v r := Nat.le_mul_of_pos_right _ hr
  have he : symbols v r = 5+7*v+7*arity v r := by
    unfold symbols Trigger.budget PrefixFormula.budget arity
    ring
  refine ⟨by omega,?_,Nat.mul_le_mul_right _ (by omega : symbols v r ≤ 8*arity v r),?_⟩
  · apply Function.Embedding.nonempty_of_card_le
    apply tag_count.trans
    rw [sites]
    simp only [Bits,Fields,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,pow_succ]
    have : arity v r ≤ 2 ^ height (arity v r) := Nat.le_pow_clog (by decide) _
    omega
  have hh : 1 < height (arity v r) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by norm_num; omega)
  exact le_trans (by omega : _ ≤ symbols v r * 3)
    (Nat.mul_le_mul_left _ (by omega : 3 ≤ height (arity v r)+2))

theorem menus (hv : 0 < v) (hr : 0 < r) :
    Fintype.card (Menu (arity v r) (physical v r)) ≤ physical v r ^ 2 ∧
    ∀ e : Names v r, ∃ F : Menu (arity v r) (physical v r) → Column (Labels v) r,
      (∀ j, Affine (F j)) ∧ Valid (sat e (symbols v r)) F := by
  have hl := (dimensions hv hr).2.2.2
  constructor
  · simp only [Menu,Fintype.card_prod,Fintype.card_fin,sq]
    calc
      _ ≤ (arity v r+2) * (8 * (2 * physical v r)) := by gcongr; omega
      _ = 16 * (arity v r+2) * physical v r := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hl
  intro e
  have hx : Fintype.card (Bits (Physical v r)) ≤ 2 ^ physical v r := by
    simp [Bits,physical]
  have hu := universal hx (sat e (symbols v r))
  rw [sites] at hu
  exact hu

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
