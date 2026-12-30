import MettapediaFourColor.LocalPortTrinityLaw
import MettapediaFourColor.LocalPortOppositeRoute

/-!
# Comparing openings through intersecting hexagons
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Trinity
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {x y h t : V} {b : Fin 7 → V}

variable [G.LocallyFinite] {S : V → Prop} {P : (V → Ink) → Prop}
  {e a : G.Dart} {n m : ℕ}

open Triple (dart rate Lead Blocked)

def scale : Fin 6 → ℕ := ![2,2,3,2,2,3]

/-- Each constructor records how many copies of one opening can
be compared with the given number of copies of the other. The sites
in S are precisely the sites allowed to move without an exterior edge. -/
inductive Compare (R : Data G) (S : V → Prop) : G.Dart → G.Dart → ℕ → ℕ → Prop
  | triangle {x y h : V} {b : Fin 7 → V} (f : Triangle.Rows R x y h b) (z : G.degree (b 2) = 5)
      (free : ∀ i, patch x y h b i → S i) (i j : Fin 6) :
      Compare R S (dart (f.c.spoke i)) (dart (f.c.spoke j)) (scale j) (scale i)
  | follow {a e : G.Dart} : Lead R S e a → Compare R S e a 1 1
  | across {a e : G.Dart} : Opposite.Send R S e a → Compare R S e a 9 4
  | bend {a e : G.Dart} : Opposite.Step R S e a → Compare R S e a 5 4
  | join {a e c : G.Dart} {n m u v : ℕ} : Compare R S e a n m → Compare R S a c u v →
      Compare R S e c (u * n) (m * v)

section Counts
variable [Fintype V] [DecidableEq V]

theorem by_row (cuts : Disks R) (blocked : Blocked R S P) (f : Triangle.Rows R x y h b)
    (deg : G.degree (b 2) = 5) (free : ∀ i, patch x y h b i → S i) (i : Fin 6) :
    2 * rate P (dart (f.c.spoke i)) = scale i * count P G h x := by
  obtain ⟨eq,j,k,l,r⟩ := split cuts blocked f deg
    (free _ (.inl (.inl rfl))) (free _ (.inl (.inr (.inl rfl))))
    (free _ (.inl (.inr (.inr rfl)))) (free _ (.inr rfl))
  change 2 * count P G h (Triangle.third x y b i) = _
  fin_cases i
  exacts [rfl,congrArg (2 * ·) eq,j,congrArg (2 * ·) k,congrArg (2 * ·) l,r]

theorem Compare.bound (t : Compare R S e a n m) (cuts : Disks R)
    (sevens : Opposite.Cuts R) (blocked : Blocked R S P) :
    (n : ℤ) * rate P e ≤ (m : ℤ) * rate P a := by
  induction t with
  | triangle f deg free i j =>
    have left := by_row cuts blocked f deg free i
    have right := by_row cuts blocked f deg free j
    apply le_of_mul_le_mul_left _ (show (0:ℤ) < 2 by decide)
    rw [mul_left_comm, left, mul_left_comm 2, right, mul_left_comm]
  | follow t => simpa only [Nat.cast_one,one_mul] using t.compare blocked
  | across t => simpa only [Nat.cast_ofNat] using t.grow sevens blocked
  | bend t => simpa only [Nat.cast_ofNat] using t.grow sevens blocked
  | @join a e c n m u v _ _ left right =>
    rw [Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_assoc]
    exact (mul_le_mul_of_nonneg_left left (Int.natCast_nonneg u)).trans
      ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left right (Int.natCast_nonneg m)))

end Counts

/-- All the weights in a closed comparison refer to one and the same
class of colourings, even when the contributing patches overlap. -/
theorem Compare.repair [Finite V] {p : V → Ink} (t : Compare R S e e n m)
    (less : m < n) (atlas : Triple.Atlas R) (cuts : Disks R) (sevens : Opposite.Cuts R)
    (start : Defect G e.fst e.snd p) :
    ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  classical
  let _ := Fintype.ofFinite V
  by_contra fail
  let P := Vertex.Route (erase G S) p
  have blocked : Blocked R S P := ⟨atlas,.orbit _ p,fun q r ok => fail ⟨q,r,ok⟩⟩
  have pos : 0 < rate P e := counted.mpr ⟨p,start,.refl⟩
  exact (mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr less) pos).not_ge (t.bound cuts sevens blocked)

end
end FourColor.Augment.Local.Port.Dual.Moment.Trinity
