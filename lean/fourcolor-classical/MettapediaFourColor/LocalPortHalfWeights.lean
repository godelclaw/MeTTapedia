import MettapediaFourColor.LocalPortHalfSupply
import MettapediaFourColor.LocalPortTrinityPaths
/-!
# Exact weights at the far hexagon and comparison along paths
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Slope
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts PlanarCuts.Measure
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {x y h r s : V} {b : Fin 7 → V}


variable [G.LocallyFinite] {S : V → Prop} {P : (V → Ink) → Prop}
  {e a i : G.Dart} {n m : ℕ}

open Triple (dart rate Lead Blocked)

/-- The spokes of j in the order y, u, s, r, k, h, in quarter units
of the count on hy. This row requires a third five on xy. -/
def quarter : Fin 6 → ℕ := ![4, 8, 5, 5, 7, 6]

/-- Combine full six-spoke rows with hexagon and heptagon paths.
Reverse traversal across a row is allowed and interchanges the weights. -/
inductive Ratio (R : Data G) (S : V → Prop) : G.Dart → G.Dart → ℕ → ℕ → Prop
  | row {x y h r s : V} {b : Fin 7 → V} (f : Rows R x y h b r s)
      (deg : G.degree (b 2) = 5) (sx : S x) (sy : S y)
      (sz : S (b 2)) (sh : S h) (sj : S (b 4)) (i k : Fin 6) :
      Ratio R S (dart (f.cap.spoke i)) (dart (f.cap.spoke k)) (quarter k) (quarter i)
  | weak {a e : G.Dart} : Pass R S e a → Ratio R S e a 1 1
  | turn {a e : G.Dart} {m n : ℕ} : Trinity.Compare R S e a n m → Ratio R S e a n m
  | join {a e c : G.Dart} {n m u v : ℕ} :
      Ratio R S e a n m → Ratio R S a c u v → Ratio R S e c (u * n) (m * v)

section Count
variable [Fintype V] [DecidableEq V]

theorem far_row (cuts : Disks R) (third : Trinity.Disks R) (blocked : Blocked R S P)
    (f : Rows R x y h b r s) (deg : G.degree (b 2) = 5)
    (sx : S x) (sy : S y) (sz : S (b 2)) (sh : S h) (sj : S (b 4)) (i : Fin 6) :
    4 * rate P (dart (f.cap.spoke i)) = quarter i * count P G h y := by
  obtain ⟨_, _, u, k, lat, same, _⟩ := profile cuts blocked f sx sy sh sj
  obtain ⟨hy, hj, _, _, _⟩ := Trinity.split third blocked f.core deg sx sy sz sh
  have eq : count P G (b 4) y = count P G h y := by
    rw [symmetric _ _ _ y, symmetric _ _ h y]
    exact (f.core.b'.add 4).five_counts blocked.atlas.geo.triangular
      (blocked.atlas.five (f.core.b'.add 4)) (blocked.at_one sy) blocked.no
  have sym := symmetric P G (b 4) h
  change 4 * count P G (b 4) (tail y h b r s i) = _
  fin_cases i
  · change 4 * count P G (b 4) y = 4 * _
    rw [eq]
  · change 4 * count P G (b 4) (b 3) = 8 * _
    omega
  · change 4 * count P G (b 4) s = 5 * _
    omega
  · change 4 * count P G (b 4) r = 5 * _
    omega
  · change 4 * count P G (b 4) (b 5) = 7 * _
    omega
  · change 4 * count P G (b 4) h = 6 * _
    omega

theorem Ratio.bound (t : Ratio R S e a n m) (cuts : Disks R) (third : Trinity.Disks R)
    (sevens : Opposite.Cuts R) (blocked : Blocked R S P) :
    (n : ℤ) * rate P e ≤ (m : ℤ) * rate P a := by
  induction t with
  | row f deg sx sy sz sh sj i k =>
    have left := far_row cuts third blocked f deg sx sy sz sh sj i
    have right := far_row cuts third blocked f deg sx sy sz sh sj k
    apply le_of_mul_le_mul_left _ (show (0:ℤ) < 4 by decide)
    rw [mul_left_comm, left, mul_left_comm 4, right, mul_left_comm]
  | weak t => simpa only [Nat.cast_one, one_mul] using t.compare cuts blocked
  | turn t => exact t.bound third sevens blocked
  | @join a e c n m u v _ _ left right =>
    rw [Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_assoc]
    exact (mul_le_mul_of_nonneg_left left (Int.natCast_nonneg u)).trans
      ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left right (Int.natCast_nonneg m)))

end Count

theorem Ratio.repair [Finite V] {p : V → Ink} (t : Ratio R S e e n m)
    (less : m < n) (atlas : Triple.Atlas R) (cuts : Disks R) (third : Trinity.Disks R)
    (sevens : Opposite.Cuts R) (start : Defect G e.fst e.snd p) :
    ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  classical
  let _ := Fintype.ofFinite V
  by_contra fail
  let P := Vertex.Route (erase G S) p
  have blocked : Blocked R S P := ⟨atlas, .orbit _ p, fun q r ok => fail ⟨q, r, ok⟩⟩
  have pos : 0 < rate P e := counted.mpr ⟨p, start, .refl⟩
  exact (mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr less) pos).not_ge
    (t.bound cuts third sevens blocked)

end
end FourColor.Augment.Local.Port.Dual.Moment.Slope
