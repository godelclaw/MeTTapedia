import MettapediaFourColor.LocalPortRollingReturns

/-!
# Carry and path laws for binary counts
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

namespace Balance

/-- State bits use ordinary binary notation. Cost and carry wires
are true for zero, so a conjunction records absence on a whole interval. -/
def carry (c : Bool) : ℕ := (!c).toNat

def Cell (a b d c e : Bool) : Prop :=
  a.toNat + carry d + carry c = b.toNat + 2 * carry e

def Segment (a b d c e : Bool) : Prop :=
  e = true → a.toNat ≤ b.toNat ∧ (a = b → d = true ∧ c = true)

def Closed (d c e : Bool) : Prop :=
  e = true → d = true ∧ c = true

variable {a b j d c e t u v f : Bool}

theorem cell (s : Cell a b d c e) : Segment a b d c e := by
  intro out
  subst e
  have eq : a.toNat + carry d + carry c = b.toNat + 2 * 0 := s
  refine ⟨by omega, ?_⟩
  rintro rfl
  have clear (k : Bool) (h : carry k = 0) : k = true := by
    cases k <;> simp_all [carry]
  exact ⟨clear d (by omega), clear c (by omega)⟩

theorem merge (s : Segment a b d c e) (h : Segment b j t u v) :
    Segment a j (d && t) (c && u) (e && v) := by
  intro top
  obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp top
  obtain ⟨ab,p⟩ := s l
  obtain ⟨bj,q⟩ := h r
  refine ⟨ab.trans bj, ?_⟩
  rintro rfl
  have same : a = b := by cases a <;> cases b <;> simp_all
  simp [(p same).1, (p same).2, (q same.symm).1, (q same.symm).2]

theorem close (s : Segment a a d c e) : Closed d c e :=
  fun top => (s top).2 rfl

theorem stack (s : Closed d c f) (h : Closed t f e) : Closed (d && t) c e := by
  intro out
  obtain ⟨t0,f0⟩ := h out
  obtain ⟨d0,c0⟩ := s f0
  simp [d0, t0, c0]

def bit (x : ℕ) := decide (x % 2 = 1)

/-- One edge of an arbitrary path, read from the least significant bit.
The link carries are shared by consecutive digit positions. -/
def Column : ℕ → ℕ → ℕ → ℕ → Bool → Bool → Prop
  | 0, x, y, z, c, e => x = 0 ∧ y = 0 ∧ z = 0 ∧ c = e
  | w + 1, x, y, z, c, e =>
    ∃ f, Cell (bit x) (bit y) (!bit z) c f ∧ Column w (x / 2) (y / 2) (z / 2) f e

theorem bit_value (x : ℕ) : (bit x).toNat = x % 2 := by
  by_cases h : x % 2 = 1
  · simp [bit,h]
  · have u : x % 2 = 0 := by omega
    simp [bit,u]

theorem digits {x y z : ℕ} : Cell (bit x) (bit y) (!bit z) c f ↔
    x % 2 + z % 2 + carry c = y % 2 + 2 * carry f := by
  simp only [Cell, carry, Bool.not_not, bit_value]

theorem column_iff {w x y z : ℕ} :
    Column w x y z c e ↔ x < 2 ^ w ∧ y < 2 ^ w ∧ z < 2 ^ w ∧
      x + z + carry c = y + 2 ^ w * carry e := by
  induction w generalizing x y z c with
  | zero =>
    cases c <;> cases e <;> simp [Column, carry] <;> omega
  | succ w ih =>
    have bound : carry c ≤ 1 := by cases c <;> decide
    cases e <;> simp only [Column, Bool.exists_bool, digits, ih, pow_succ,
      show carry false = 1 from rfl, show carry true = 0 from rfl,
      Nat.mul_one, Nat.mul_zero] <;> omega

end Balance

end
end FourColor.Augment.Local.Port.Dual.Rolling
