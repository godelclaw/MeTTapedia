import MettapediaFourColor.TwoChordCap
import MettapediaFourColor.MixedCapInduction

/-!
# A physical boundary field which the entire cap cannot extend

If the first annular row uses only colours zero and one, its adjacent
boundary cycle uses only two and three. Those boundary constraints leave
the triangle 9--10--11 only zero and one. The contradiction permits every
cap vertex to change; the retained annular row alone causes the failure.
This is a prescribed-witness obstruction, not noncolourability.
-/

namespace FourColor.TwoChordCap

open SimpleGraph Color CappedAnnulus
set_option backward.isDefEq.respectTransparency false

def Low (c : Color) : Prop := c = c0 ∨ c = c1
def High (c : Color) : Prop := c = c2 ∨ c = c3
instance (c : Color) : Decidable (Low c) := by unfold Low; infer_instance
instance (c : Color) : Decidable (High c) := by unfold High; infer_instance

private theorem remaining : ∀ a b z : Color, Low a → Low b → a ≠ b →
    z ≠ a → z ≠ b → High z := by decide +kernel
private theorem same_other : ∀ a b z : Color, High a → High b → High z →
    a ≠ z → b ≠ z → a = b := by decide +kernel
private theorem complementary : ∀ a b z : Color, High a → High b → a ≠ b →
    z ≠ a → z ≠ b → Low z := by decide +kernel
private theorem no_triangle : ∀ a b c : Color, Low a → Low b → Low c →
    a ≠ b → b ≠ c → c ≠ a → False := by decide +kernel

abbrev Whole (right : CapData) (n : ℕ) := CappedAnnulus.graph certified right n
def vertex (right : CapData) (n : ℕ) (v : Cap) : CappedAnnulus.Vertex certified right n :=
  .inl (.inl v)
def row (right : CapData) (n : ℕ) (c : Column) : CappedAnnulus.Vertex certified right n :=
  .inr (0,c)

theorem boundary_high (right : CapData) (n : ℕ) (C : (Whole right n).Coloring Color)
    (low : ∀ c, Low (C (row right n c))) (v : Cap) (boundary : 12 ≤ v.val) :
    High (C (vertex right n v)) := by
  obtain ⟨c,d,consecutive,attach_c,attach_d⟩ := boundary_two v boundary
  have cd : (Whole right n).Adj (row right n c) (row right n d) := Or.inl ⟨rfl,consecutive⟩
  have vc : (Whole right n).Adj (vertex right n v) (row right n c) := ⟨rfl,attach_c⟩
  have vd : (Whole right n).Adj (vertex right n v) (row right n d) := ⟨rfl,attach_d⟩
  exact remaining _ _ _ (low c) (low d) (C.valid cd) (C.valid vc) (C.valid vd)

/-- Even recolouring the whole 28-vertex cap cannot preserve this row. -/
theorem no_two_colour_row (right : CapData) (n : ℕ) (C : (Whole right n).Coloring Color)
    (low : ∀ c, Low (C (row right n c))) : False := by
  let f : Cap → Color := fun v => C (vertex right n v)
  have high (v : Cap) (h : 12 ≤ v.val) : High (f v) := boundary_high right n C low v h
  have valid (u v : Cap) (edge : graph.Adj u v) : f u ≠ f v := C.valid edge
  have equal_hats : f 18 = f 19 := same_other _ _ _
    (high 18 (by decide)) (high 19 (by decide)) (high 26 (by decide))
    (valid 18 26 (by decide +kernel)) (valid 19 26 (by decide +kernel))
  have equal25 : f 25 = f 26 := same_other _ _ _
    (high 25 (by decide)) (high 26 (by decide)) (high 18 (by decide))
    (valid 25 18 (by decide +kernel)) (valid 26 18 (by decide +kernel))
  have equal27 : f 27 = f 26 := same_other _ _ _
    (high 27 (by decide)) (high 26 (by decide)) (high 19 (by decide))
    (valid 27 19 (by decide +kernel)) (valid 26 19 (by decide +kernel))
  have low9 : Low (f 9) := complementary _ _ _ (high 18 (by decide)) (high 26 (by decide))
    (valid 18 26 (by decide +kernel)) (valid 9 18 (by decide +kernel))
    (by rw [← equal25]; exact valid 9 25 (by decide +kernel))
  have low10 : Low (f 10) := complementary _ _ _ (high 18 (by decide)) (high 26 (by decide))
    (valid 18 26 (by decide +kernel)) (valid 10 18 (by decide +kernel))
    (valid 10 26 (by decide +kernel))
  have low11 : Low (f 11) := complementary _ _ _ (high 18 (by decide)) (high 26 (by decide))
    (valid 18 26 (by decide +kernel))
    (by rw [equal_hats]; exact valid 11 19 (by decide +kernel))
    (by rw [← equal27]; exact valid 11 27 (by decide +kernel))
  exact no_triangle _ _ _ low9 low10 low11 (valid 9 10 (by decide +kernel))
    (valid 10 11 (by decide +kernel)) (valid 11 9 (by decide +kernel))

private theorem low_bit : ∀ b : Bool, Low (Color.ofBits false b) := by decide +kernel

theorem base_first_row_low (n : ℕ) (c : Column) :
    Low (MixedCapFamily.baseColouring n (.inr (0,c))) := by
  change Low (Color.ofBits false _)
  exact low_bit _

theorem smaller_field (n : ℕ) :
    ∃ field : (MixedCapFamily.graph .collapsed .exchanged n).Coloring Color,
      ∀ c : Column, Low (field (.inr (0,c))) := by
  obtain ⟨field,rows⟩ := MixedCapFamily.whole_field .collapsed .exchanged n
  exact ⟨field,fun c => by rw [rows]; exact base_first_row_low n c⟩

/-- A complete proper smaller field exists, yet every extension must
change at least one retained row value. Exterior choices are not exhausted. -/
theorem prescribed_witness_obstruction (n : ℕ) :
    ∃ field : (MixedCapFamily.graph .collapsed .exchanged n).Coloring Color,
      ¬∃ full : (Whole (MixedCapFamily.cap .exchanged) n).Coloring Color,
        ∀ c : Column, full (row (MixedCapFamily.cap .exchanged) n c) = field (.inr (0,c)) := by
  obtain ⟨field,low⟩ := smaller_field n
  refine ⟨field,?_⟩
  rintro ⟨full,fixed⟩
  exact no_two_colour_row _ n full (fun c => by rw [fixed]; exact low c)

end FourColor.TwoChordCap
