import Mettapedia.QuantumTheory.YangMills.TransferSectors
import Mettapedia.QuantumTheory.YangMills.TwistPlanes
import Mettapedia.QuantumTheory.YangMills.SU2PurityTest

/-!
# Incompatible finite volume tests before and after summing twists

Combine the projection identities in each direction without identifying
the spectra in different frames. A small ordinary defect forces every
twisted partition ratio near one. A small defect for the projected sum
instead forces almost all its weight onto the zero label.
-/

set_option autoImplicit false
noncomputable section

open Finset Real
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.TwistDichotomy
open TwistPlanes CenteredConnectors
open StrongCouplingCrossing (Plane)
open SU2PurityTest (Size dbl twice commute all_double)
open TransferDefect

abbrev Boxes := Size → Label → ℝ

/-- Multiply one length by a positive integer. At zero use the first
even length, which has no effect on a positive moment. -/
def stretch (i : Axis) (x : Size) (q : ℕ) : Size :=
  Function.update x i ⟨(x i : ℕ)*q-1+1, Nat.succ_pos _⟩

@[simp] theorem stretch_one (i : Axis) (x : Size) : stretch i x 1 = x := by
  have hh : (⟨(x i : ℕ)*1-1+1, Nat.succ_pos _⟩ : ℕ+) = x i := by
    apply Subtype.ext
    change (x i : ℕ)*1-1+1 = (x i : ℕ)
    rw [mul_one]
    exact Nat.sub_add_cancel (x i).2
  rw [stretch,hh,Function.update_eq_self]

@[simp] theorem stretch_two (i : Axis) (x : Size) : stretch i x 2 = dbl i x := by
  unfold stretch dbl
  congr 1
  apply Subtype.ext
  exact Nat.sub_add_cancel (Nat.mul_pos (x i).2 (by decide : 0 < 2))

def remove (i : Axis) (w : Label) := join i (((join i).symm w).1,0)

theorem remove_apply (i : Axis) (w : Label) (p : Plane 4) :
    remove i w p = if Touches i p then 0 else w p := by
  obtain ⟨⟨m,h⟩,rfl⟩ := (join i).surjective w
  obtain ⟨a,rfl⟩ := (orient i).surjective p
  cases a with
  | inl l => simp [remove,temporal,touches_temporal]
  | inr l => simp [remove,spatial,avoids_spatial]

theorem remove_three (w : Label) : remove 2 (remove 1 (remove 0 w)) = 0 := by
  funext p
  have he : Touches 0 p ∨ Touches 1 p ∨ Touches 2 p := by
    have hp := p.2
    unfold Touches
    omega
  rcases he with h|h|h <;> simp [remove_apply,h]

def ray (W : Boxes) (i : Axis) (x : Size) (m : Magnetic) (q : ℕ) (g : Electric) :=
  W (stretch i x q) (join i (m,g))

structure System (W : Boxes) : Prop where
  pos : ∀ x, 0 < W x 0
  sector : ∀ i x m, TransferSectors.Sector (ray W i x m)

def periodic (W : Boxes) (x : Size) := W x 0
def projected (W : Boxes) (x : Size) := gauged (W x)

namespace System

variable {W : Boxes} (h : System W)
include h

theorem nonneg (x : Size) (w : Label) : 0 ≤ W x w := by
  obtain ⟨⟨m,g⟩,rfl⟩ := (join 0).surjective w
  simpa [ray] using (h.sector 0 x m).positive 1 g

theorem drop (i : Axis) (x : Size) (w : Label) :
    W x w ≤ W x (remove i w) ∧
    2 * W (dbl i x) (remove i w) ≤ W x (remove i w) ^ 2 + W x w ^ 2 := by
  obtain ⟨⟨m,g⟩,rfl⟩ := (join i).surjective w
  simpa [ray,remove] using And.intro ((h.sector i x m).upper 1 g) ((h.sector i x m).fold g)

theorem upper (x : Size) (w : Label) : W x w ≤ W x 0 := by
  have he := (h.drop 2 x (remove 1 (remove 0 w))).1
  rw [remove_three] at he
  exact ((h.drop 0 x w).1.trans (h.drop 1 x _).1).trans he

theorem projected_pos (x : Size) : 0 < projected W x := by
  unfold projected gauged
  exact div_pos ((h.pos x).trans_le (single_le_sum (fun w _ => h.nonneg x w)
    (mem_univ 0))) (by norm_num)

theorem signed (i : Axis) (x : Size) :
    0 ≤ ∑ g, character g * W x (join i (0,g)) := by
  simpa only [ray,stretch_one] using
    (h.sector i x 0).signed character character_add character_zero

theorem bound (i : Axis) (x : Size) :
    periodic W (dbl i x) ≤ periodic W x * neutral (W x) i := by
  simpa only [ray,stretch_one,stretch_two,periodic,neutral,TwistPlanes.trivial,
    TransferSectors.neutral,electric_card,Nat.cast_ofNat] using (h.sector i x 0).bound

theorem sum_bound (i : Axis) (x : Size) :
    projected W (dbl i x) ≤ projected W x * neutral (W x) i := by
  have he (m : Magnetic) := (h.sector i x 0).compare (h.sector i x m)
    (by intro q _; simp only [ray,TwistPlanes.trivial]; exact h.upper _ _)
  rw [projected,projected,gauged_eq _ i,gauged_eq _ i,sum_mul]
  apply sum_le_sum
  intro m _
  simpa only [TransferSectors.neutral,ray,stretch_one,stretch_two,neutral,electric_card,
    Nat.cast_ofNat] using he m

theorem le_periodic (i : Axis) (x : Size) : neutral (W x) i ≤ periodic W x := by
  simpa only [TransferSectors.neutral,ray,stretch_one,neutral,electric_card,
    Nat.cast_ofNat,TwistPlanes.trivial,periodic] using (h.sector i x 0).neutral_le 1

theorem le_projected (i : Axis) (x : Size) : neutral (W x) i ≤ projected W x := by
  rw [projected,gauged_eq _ i]
  exact single_le_sum (f := fun m => (∑ g, W x (join i (m,g))) / 8)
    (fun m _ => div_nonneg (sum_nonneg fun _ _ => h.nonneg _ _) (by norm_num)) (mem_univ 0)

end System

/-- Volume terms cancel in the full test. -/
def delta (X : Size → ℝ) (x : Size) := 16 * log (X x) - log (X (twice x))

def cost (X : Size → ℝ) (i : Axis) (x : Size) :=
  2 * log (X x) - log (X (dbl i x))

structure Control (W : Boxes) (X : Size → ℝ) : Prop where
  pos : ∀ x, 0 < X x
  step : ∀ i x, X (dbl i x) ≤ X x * neutral (W x) i
  part : ∀ i x, neutral (W x) i ≤ X x

namespace Control

variable {W : Boxes} {X : Size → ℝ} (h : Control W X)
include h

theorem exponential (i : Axis) (x : Size) :
    Real.exp (-cost X i x) = X (dbl i x) / X x ^ 2 := by
  rw [cost, neg_sub, exp_sub, exp_log (h.pos _), two_mul,exp_add,exp_log (h.pos x),sq]

theorem single (i : Axis) (x : Size) :
    Real.exp (-cost X i x) * X x ≤ neutral (W x) i := by
  rw [h.exponential,div_mul_eq_mul_div, div_le_iff₀ (by exact pow_pos (h.pos x) _)]
  exact (mul_le_mul_of_nonneg_right (h.step i x) (h.pos x).le).trans_eq (by ring)

theorem nonneg (i : Axis) (x : Size) : 0 ≤ cost X i x := by
  have he := (h.single i x).trans (h.part i x)
  rw [mul_le_iff_le_one_left (h.pos x), exp_le_one_iff, neg_nonpos] at he
  exact he

theorem first (i : Axis) (x : Size) : 8 * cost X i x ≤ delta X x := by
  have aux (a b c : Axis) (he : twice x = dbl c (dbl b (dbl a (dbl i x)))) :
      8 * cost X i x ≤ delta X x := by
    have hu := h.nonneg a (dbl i x)
    have hv := h.nonneg b (dbl a (dbl i x))
    have hw := h.nonneg c (dbl b (dbl a (dbl i x)))
    rw [delta,he]
    unfold cost at *
    linarith
  fin_cases i
  · exact aux 1 2 3 (all_double x).symm
  · apply aux 0 2 3
    rw [← all_double, double,commute 1 0 x]
    rfl
  · apply aux 0 1 3
    rw [← all_double, double,commute 2 1 _,commute 2 0 x]
    rfl
  · apply aux 0 1 2
    rw [← all_double, double,commute 3 2 _,commute 3 1 _,commute 3 0 x]
    rfl

theorem shape (i : Axis) (x : Size) :
    Real.exp (-delta X x / 8) * X x ≤ neutral (W x) i :=
  (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [h.first i x])) (h.pos x).le).trans
    (h.single i x)

end Control

namespace System

variable {W : Boxes} (h : System W)
include h

theorem ordinary : Control W (periodic W) := ⟨h.pos,h.bound,h.le_periodic⟩
theorem summed : Control W (projected W) := ⟨h.projected_pos,h.sum_bound,h.le_projected⟩

theorem trade {X : Size → ℝ} (hc : Control W X) (x : Size) :
    24 * (Real.exp (-delta X x / 8) * X x) ≤ 3 * periodic W x + 8 * projected W x := by
  have he := sum_le_sum (s := univ) (fun i _ => hc.shape i x)
  simp only [sum_const,card_univ,nsmul_eq_mul,Axis,Fintype.card_fin,Nat.cast_ofNat] at he
  have hu := TwistPlanes.count (h.nonneg x) (fun i => h.signed i x)
  unfold projected periodic
  linarith

theorem incompatible (x : Size) :
    8 * log (24/11) ≤ max (delta (periodic W) x) (delta (projected W) x) := by
  by_contra! hlt
  have aux {X : Size → ℝ} (hc : Control W X) (hX : delta X x < 8 * log (24/11)) :
      11 * X x < 3 * periodic W x + 8 * projected W x := by
    have hh : 11 / 24 < Real.exp (-delta X x / 8) := by
      rw [← log_lt_log_iff (by norm_num) (exp_pos _), log_exp,
        show (11:ℝ)/24 = (24/11)⁻¹ by norm_num,log_inv]
      linarith
    linarith only [mul_lt_mul_of_pos_right hh (hc.pos x), h.trade hc x]
  linarith [aux h.ordinary (lt_of_le_of_lt (le_max_left _ _) hlt),
            aux h.summed (lt_of_le_of_lt (le_max_right _ _) hlt)]

theorem gauge (x : Size) :
    1 - periodic W x / (8 * projected W x) ≤ delta (projected W) x / 4 := by
  have hY := h.summed.pos x
  have he := sum_le_sum (s := univ) (fun i _ => h.summed.shape i x)
  simp only [sum_const,card_univ,nsmul_eq_mul,Axis,Fintype.card_fin,Nat.cast_ofNat] at he
  have hu : 4 * ∑ i, neutral (W x) i ≤ periodic W x + 8 * projected W x :=
    count_nonempty (h.nonneg x)
  have hl := mul_le_mul_of_nonneg_right (add_one_le_exp (-delta (projected W) x / 8)) hY.le
  rw [sub_le_comm, le_div_iff₀ (by positivity)]
  linarith

def loss (W : Boxes) (x : Size) (w : Label) := 1 - W x w / W x 0

theorem single_loss (x : Size) (i : Axis) (w : Label) :
    loss W x w ≤ 2 * (cost (periodic W) i x + loss W (dbl i x) (remove i w)) := by
  let R (x : Size) (w : Label) := W x w / W x 0
  let c := cost (periodic W) i x
  let y := dbl i x
  let m := remove i w
  have hn (z v) : 0 ≤ R z v := div_nonneg (h.nonneg z v) (h.pos z).le
  have hu (z v) : R z v ≤ 1 := (div_le_one (h.pos z)).mpr (h.upper z v)
  have hc : 0 ≤ c := h.ordinary.nonneg i x
  have ht : 2 * Real.exp (-c) * R y m ≤ R x m ^ 2 + R x w ^ 2 := by
    have hx := h.pos x
    have hy := h.pos y
    have he : Real.exp (-c) = W y 0 / W x 0 ^ 2 := h.ordinary.exponential i x
    rw [he]
    unfold R
    field_simp
    exact (h.drop i x w).2
  change 1 - R x w ≤ 2 * (c + (1 - R y m))
  linarith only [ht, mul_le_mul_of_nonneg_right (add_one_le_exp (-c)) (hn y m),
    mul_le_mul_of_nonneg_left (hu y m) hc,
    pow_le_one₀ (hn x m) (hu x m) (n := 2),
    mul_le_of_le_one_left (hn x w) (hu x w)]

/-- Remove all six bits with three folds, allowing a different time
direction at each fold. -/
theorem lift (x : Size) (w : Label) :
    1 - W x w / W x 0 ≤ 4 * delta (periodic W) x := by
  let y := dbl 0 x
  let z := dbl 1 y
  let u := dbl 2 z
  have he : delta (periodic W) x = 8 * cost (periodic W) 0 x +
      4 * cost (periodic W) 1 y + 2 * cost (periodic W) 2 z + cost (periodic W) 3 u := by
    rw [delta,← all_double]
    unfold cost y z u double
    ring
  have h₀ := h.single_loss x 0 w
  have h₁ := h.single_loss y 1 (remove 0 w)
  have h₂ := h.single_loss z 2 (remove 1 (remove 0 w))
  have hz : loss W u 0 = 0 := by rw [loss,div_self (h.pos u).ne',sub_self]
  rw [remove_three] at h₂
  change loss W x w ≤ _
  rw [he]
  linarith only [h₀,h₁,h₂,hz,h.ordinary.nonneg 0 x,h.ordinary.nonneg 1 y,
    h.ordinary.nonneg 3 u]

end System
end Mettapedia.QuantumTheory.YangMills.TwistDichotomy
