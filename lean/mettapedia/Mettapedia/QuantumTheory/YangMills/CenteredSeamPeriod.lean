import Mettapedia.QuantumTheory.YangMills.CenteredSeamCost

/-!
# Quadratic gauge cost for a flat change on the last draw

In one direction let the terminal period be one. Copy a constant
link in this direction, then change it only on the last draw.
Every parallel periodic line retains the old holonomy. This test
charges the full Wilson plaquettes, including the double seams.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Seam

open CenteredConnectors CenteredWords CenteredTileBound CellGauge CellGauge.Tube
open SU2WilsonBlockPilot (SU2)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k m : ℕ}

def flux (n : Axis → ℕ) (u : SU2) : Field (Box n) SU2 :=
  fun l => if l.2 = 0 then u else 1

theorem flux_flat (u : SU2) (x : Box (grid k n m)) (i j : Axis) :
    front (copies k (flux n u) m) x i j = 0 := by
  induction m with
  | zero =>
    change Box n at x
    change front (flux n u) x i j = 0
    rw [two_paths]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [flux,gap,hi,hj]
  | succ m ih =>
    change front (copy k (copies k (flux n u) m)) x i j = 0
    obtain ⟨⟨y,⟨z,hz⟩⟩,he⟩ := (point_bij (n := grid k n m) k).surjective x
    change point k (grid k n m) y z = x at he
    rw [← he,copy_front _ y hz,ih]
    simp

omit [∀ i, NeZero (n i)] in
theorem period (hn : n 0 = 1) (x : Box n) (u v q : ℕ) (k m : ℕ) :
    sheet k m x u v (2*half k m+1) q = sheet k m x u v 0 q := by
  funext j
  have he : (((2*half k m+1:ℕ) : ZMod (grid k n m 0))) = 0 := by
    have hh : 2*half k m+1 = grid k n m 0 := by rw [side,grid_size,hn,mul_one]
    exact (congrArg (fun z : ℕ => (z : ZMod (grid k n m 0))) hh).trans (ZMod.natCast_self _)
  simp only [sheet,atOffset,project,Pi.add_apply,Int.cast_add]
  congr 1
  fin_cases j
  · change ((((2*half k m+1:ℕ):ℤ) : ZMod (grid k n m 0))) = ((0:ℤ) : ZMod (grid k n m 0))
    rwa [Int.cast_natCast,Int.cast_zero]
  · rfl
  · rfl
  · rfl

theorem loop (hn : n 0 = 1) (a : SU2) (g : Box (grid k n m) → SU2)
    (x : Box n) (u v : Width k m) {q : ℕ} (hq : q < 2*half k m+1) :
    gap 1 a ^ 2 / ((2*(k:ℝ)+1)^m) ≤ ∑ p ∈ range (2*half k m+1),
        error (flux n a) g (sheet k m x u v p q) 0 := by
  let G (p : ℕ) := g (sheet k m x u v p q)
  have he := line G a (Nat.zero_le (half k m))
    (show half k m < 2*half k m+1 by omega) le_rfl
  have hp : G (2*half k m+1) = G 0 := congrArg g (period hn x u v q k m)
  have hz : gap (G 0) (a * G 0) = gap 1 a := by
    simpa only [one_mul] using right 1 a (G 0)
  rw [hp,hz,Nat.sub_zero,side k m] at he
  push_cast at he
  rw [← side k m] at he
  apply (div_le_iff₀' (by positivity)).mpr
  refine he.trans_eq (congrArg _ (sum_congr rfl fun p h => ?_))
  rw [error,horizontal k m (flux n a) x u v (mem_range.mp h) hq,← right_step]
  simp [flux,G]

theorem quadratic (hn : n 0 = 1) (a : SU2) (g : Box (grid k n m) → SU2) :
    ((2*(k:ℝ)+1)^m)^2 * mass 1 (flux n a) ≤
      mass (gauge (unit (grid k n m)) g 1) (copies k (flux n a) m) := by
  let V := flux n a
  refine le_trans ?_ (paid V g)
  refine le_trans ?_ (sum_le_sum (fun y _ => le_add_of_nonneg_right (error_nn V g y 1)))
  refine le_trans ?_ (sheets k m (fun y => error V g y 0) (fun _ => error_nn ..))
  rw [mass,mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h (u v : Width k m) :
      ∑ _q ∈ range (2*half k m + 1), gap 1 a ^ 2 / ((2*(k:ℝ)+1)^m) ≤
        ∑ p ∈ range (2*half k m+1), ∑ q ∈ range (2*half k m+1),
          error V g (sheet k m x u v p q) 0 := by
    conv => rhs; rw [sum_comm]
    exact sum_le_sum fun q hq => loop hn a g x u v (mem_range.mp hq)
  refine le_trans ?_ (sum_le_sum (fun u _ => sum_le_sum (fun v _ => h u v)))
  have he : ∑ i, gap ((1 : Field (Box n) SU2) (x,i)) (flux n a (x,i))^2 = gap 1 a ^ 2 := by
    simp [Axis,Fin.sum_univ_four,flux,gap]
  rw [he]
  simp only [sum_const,card_univ,Width,Fintype.card_fin,nsmul_eq_mul,card_range,side]
  push_cast
  field_simp
  exact le_rfl

/-- All input and reference plaquettes are flat. The sole draw cost
is positive and independent of depth, and every gauge incurs the
displayed quadratic distance on the finest level. -/
theorem flat_witness (hn : n 0 = 1) (k : ℕ) :
    ∃ V : Field (Box n) SU2, 0 < mass 1 V ∧ ∀ m : ℕ,
      Bundle k (m+1) 1 (copies k V (m+1)) (mask k n (m+1))
        (mass 1 V) (area k (m+1) * mass 1 V) ∧
      (∀ x i j, front (copies k V (m+1)) x i j = 0) ∧
      ∀ g : Box (grid k n (m+1)) → SU2,
        ((2*(k:ℝ)+1)^(m+1))^2 * mass 1 V ≤
          mass (gauge (unit (grid k n (m+1))) g 1) (copies k V (m+1)) := by
  let a := SU2WilsonAveragedCenter.minusOne
  have ha : flux n a ≠ 1 := fun h =>
    SU2WilsonAveragedCenter.minusOne_ne_one (by simpa [flux,a] using congrFun h (0,0))
  exact ⟨flux n a,mass_pos ha.symm,fun m =>
    ⟨(last_only _ k m).1,flux_flat a,quadratic hn a⟩⟩

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Seam
