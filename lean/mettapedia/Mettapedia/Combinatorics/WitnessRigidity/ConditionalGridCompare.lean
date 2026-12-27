import Mettapedia.Combinatorics.WitnessRigidity.ConditionalGridSign

/-!
# The only possible internal breakpoint for a conditional event
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ConditionalGrid
open Finset JointTest ThreePoint
open scoped Classical

variable {X : Type*} [Lattice X]
variable {f g : X → ℝ} {x y : X}

noncomputable section

variable {S C : X → Prop} {a b : ℝ}

def cost (S C : X → Prop) (b : ℝ) :=
  bit (fun x => S x ∧ C x) - b • bit C

/-- The change on replacing two outcomes by their meet and join. -/
def change (f : X → ℝ) (x y : X) :=
  f (x ⊓ y) + f (x ⊔ y) - (f x + f y)

def Five (v : ℝ) := v = -2 ∨ v = -1 ∨ v = 0 ∨ v = 1 ∨ v = 2

def Small (v : ℝ) := v = -1 ∨ v = 0 ∨ v = 1

def Interior (a : ℝ) := 0 < a ∧ a < 1

def Toward (a b : ℝ) :=
  (2*b < 1 → 2*a < 1) ∧ (1 < 2*b → 1 < 2*a)

theorem five (C : X → Prop) (x y : X) : Five (change (bit C) x y) := by
  unfold Five change bit
  split_ifs <;> norm_num

omit [Lattice X] in
theorem same_signs (ha : Interior a) (hb : Interior b) (S C : X → Prop) :
    Signs (cost S C a) (cost S C b) := by
  intro x
  unfold Interior at ha hb
  by_cases hc : C x <;> by_cases hs : S x <;>
    simp [cost,bit,hc,hs,ha.1.le,ha.2.le,hb.1.le,hb.2.le] <;> grind

theorem rises_iff :
    Rises (cost S C a) x y ↔
      a * change (bit C) x y < change (bit fun z => S z ∧ C z) x y := by
  simp only [Rises,cost,change,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  constructor <;> intro h <;> linarith

theorem compare {u v : ℝ} (ha : Interior a) (hb : Interior b) (hu : Five u) (hv : Five v)
    (ht : Small u ∨ Toward a b) (h : b * u < v) : a * u < v := by
  rcases ha with ⟨ha,ha'⟩
  rcases hb with ⟨hb,hb'⟩
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · have hh : Toward a b := ht.resolve_left (by norm_num [Small])
    rcases hv with rfl|rfl|rfl|rfl|rfl <;> first | linarith | linarith [hh.2 (by linarith)]
  · rcases hv with rfl|rfl|rfl|rfl|rfl <;> linarith
  · simpa using h
  · rcases hv with rfl|rfl|rfl|rfl|rfl <;> linarith
  · have hh : Toward a b := ht.resolve_left (by norm_num [Small])
    rcases hv with rfl|rfl|rfl|rfl|rfl <;> first | linarith | linarith [hh.1 (by linarith)]

def Mild (C : X → Prop) := ∀ x y, Small (change (bit C) x y)

theorem shift (ha : Interior a) (hb : Interior b) (ht : Mild C ∨ Toward a b)
    (h : Test (cost S C a)) : Test (cost S C b) := by
  apply transfer (same_signs ha hb _ _) _ h
  intro x y he
  rw [rises_iff] at he ⊢
  exact compare ha hb (five _ _ _) (five _ _ _) (ht.imp_left fun hw => hw _ _) he

end

end Mettapedia.Combinatorics.WitnessRigidity.ConditionalGrid
