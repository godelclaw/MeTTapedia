import MettapediaFourColor.LocalPortJunctionOctagonSupply
import MettapediaFourColor.LocalPortJunctionOverload

/-!
# An allowance independent of the maximum degree

The centre pays two and a flank pays one, with a second unit if
the neighbour across the other side is a seven. Three consecutive
neighbours cannot all send a positive amount. Summing this bound
over triples works from degree nine onward.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a d h : W}

def NextSeven (R : Data G) (h p : W) : Prop :=
  ∀ x : Fin 5 → W, RimAt R p x → x 0 = h → G.degree (x 1) = 7 ∨ G.degree (x 4) = 7

def wide (R : Data G) (h p : W) : ℕ :=
  if Middle R h p then 2 else if Flank R h p then (if NextSeven R h p then 2 else 1) else 0

def active (l p r : Bool) : ℕ := if p && !(l && r) then 1 else 0

theorem upper (R : Data G) (h p : W) : wide R h p ≤ 2 := by
  unfold wide
  split_ifs <;> omega

theorem inactive (R : Data G) (h : W) (off : five G p = false) : wide R h p = 0 := by
  have n : G.degree p ≠ 5 := by simpa [five] using off
  have m : ¬Middle R h p := fun e => n e.1
  have a : ¬Flank R h p := fun e => n e.1
  simp only [wide, m, a, ite_false]

variable [Finite W]
include geo

theorem bounded (left : Corner R h p a) (right : Corner R h d p) :
    wide R h p ≤ 2 * active (five G a) (five G p) (five G d) := by
  by_cases m : Middle R h p
  · obtain ⟨l, x, r⟩ := middle_near geo m left right
    simpa [active, l, x, r] using upper R h p
  by_cases f : Flank R h p
  · rcases flank_near geo f left right with ⟨l, x, r⟩ | ⟨r, x, l⟩ <;>
      simpa [active, l, x, r] using upper R h p
  simp [wide, m, f]

theorem wide_middle (left : Corner R h p a) (right : Corner R h d p)
    (l : five G a = false) (r : five G d = false) (pos : 0 < wide R h p) : Middle R h p := by
  have no : ¬Flank R h p := by
    intro e
    simpa [l, r] using flank_near geo e left right
  unfold wide at pos
  split_ifs at pos <;> first | assumption | omega

theorem wide_flank (left : Corner R h p a) (right : Corner R h d p)
    (e : five G a = true ∨ five G d = true) (pos : 0 < wide R h p) :
    Flank R h p ∧ (2 ≤ wide R h p → G.degree a = 7 ∨ G.degree d = 7) := by
  have no : ¬Middle R h p := by
    intro m
    obtain ⟨l, _, r⟩ := middle_near geo m left right
    simp [l, r] at e
  have f : Flank R h p := by
    unfold wide at pos
    split_ifs at pos <;> first | assumption | omega
  refine ⟨f, fun extra => ?_⟩
  have s : NextSeven R h p := by
    unfold wide at extra
    split_ifs at extra <;> first | assumption | omega
  obtain ⟨b, c, row⟩ := spoke geo f.1 left right
  exact s _ row rfl

theorem triples {n : ℕ} [NeZero n] {r : Fin n → W} (row : RimAt R h r) (i : Fin n) :
    wide R h (r (i - 1)) + wide R h (r i) + wide R h (r (i + 1)) ≤ 4 := by
  have l := upper R h (r (i - 1))
  have m := upper R h (r i)
  have u := upper R h (r (i + 1))
  by_cases x : five G (r (i - 1)) = false
  · rw [inactive R h x]; omega
  by_cases y : five G (r (i + 1)) = false
  · rw [inactive R h y]; omega
  have left := row.order (i - 1)
  rw [sub_add_cancel] at left
  have b := bounded geo left (row.order i)
  simp [active, Bool.eq_true_of_not_eq_false x, Bool.eq_true_of_not_eq_false y] at b
  omega

theorem wide_total (large : 9 ≤ G.degree h) :
    3 * (∑ p ∈ G.neighborFinset h, wide R h p) ≤ 4 * G.degree h := by
  let n := G.degree h
  let : NeZero n := ⟨by unfold n; omega⟩
  obtain ⟨a, edge⟩ := (degree_pos_iff_exists_adj (G := G) (v := h)).mp (by omega)
  obtain ⟨r, row, _⟩ := RimAt.around (k := n) geo rfl edge
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ => triples geo row i
  have l : (∑ i : Fin n, wide R h (r (i - 1))) = ∑ i, wide R h (r i) :=
    Equiv.sum_comp (Equiv.subRight (1 : Fin n)) (fun i => wide R h (r i))
  have u : (∑ i : Fin n, wide R h (r (i + 1))) = ∑ i, wide R h (r i) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (fun i => wide R h (r i))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, l, u, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at b
  rw [around row]
  change 3 * (∑ i, wide R h (r i)) ≤ 4 * n
  omega

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
