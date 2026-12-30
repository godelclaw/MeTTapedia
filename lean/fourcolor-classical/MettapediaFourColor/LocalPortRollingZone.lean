import MettapediaFourColor.LocalPortRollingPayment

/-!
# Growing a region of stopping sites
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Wheel.Parallel Wheel.Parallel.Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

namespace Passage
open Triple (Blocked dart rate Lead)
variable {W : Type} {G : SimpleGraph W} {R : Data G} [G.LocallyFinite]
  {P : (W → Ink) → Prop} {S : W → Prop} {e a b : G.Dart} {n : ℕ}

variable {A : Finset G.Dart} {useStrips : Bool} {x h : W} {t : ℕ}

def fee (G : SimpleGraph W) (y z : W) : ℕ := if G.Adj y z then 1 else 2

/-- Starting with the marked fives, attach a five by one edge, a six
by two, or a seven with all but two consecutive neighbours already in
the region. The index is the maximum cumulative binary cost. -/
inductive Zone (G : SimpleGraph W) [G.LocallyFinite] (S : W → Prop) (A : Finset G.Dart) :
    W → ℕ → Prop
  | start {e : G.Dart} (mark : e ∈ A) (sh : S e.fst) (deg : G.degree e.fst = 5) :
      Zone G S A e.fst 0
  | five {h y : W} {t : ℕ} (sh : S h) (deg : G.degree h = 5) (hy : G.Adj h y)
      (left : Zone G S A y t) : Zone G S A h t
  | six {h y z : W} {m n : ℕ} (sh : S h) (deg : G.degree h = 6)
      (hy : G.Adj h y) (hz : G.Adj h z) (ne : y ≠ z)
      (left : Zone G S A y m) (right : Zone G S A z n) :
      Zone G S A h (max m n + fee G y z)
  | seven {h y z : W} {t : ℕ} (sh : S h) (deg : G.degree h = 7) (yz : G.Adj y z)
      (prior : ∀ u, G.Adj h u → u ≠ y → u ≠ z → Zone G S A u t) :
      Zone G S A h (t + 2)
  | raise {h : W} {m n : ℕ} (left : Zone G S A h m) (le : m ≤ n) : Zone G S A h n

theorem toll_cost {i j : ℚ} {m n : ℕ} (l : i ≤ 2 ^ m) (r : j ≤ 2 ^ n)
    (G : SimpleGraph W) (y z : W) :
    toll G y z * (i + j) ≤ 2^(max m n + fee G y z) := by
  have a : i ≤ 2^(max m n) := l.trans (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
  have b : j ≤ 2^(max m n) := r.trans (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
  rw [pow_add]
  unfold toll fee
  split <;> norm_num <;> linarith

theorem Zone.stop [Finite W] (geo : WheelGeometricDomain.Data R)
    (zone : Zone G S A h t) (hx : G.Adj h x) : Below R S A useStrips (dart hx) t := by
  induction zone generalizing x with
  | @start e mark sh deg =>
    exact ⟨1,by simp,.via (.five sh deg hx e.adj) (.leaf mark)⟩
  | five sh deg hy _ left =>
    obtain ⟨i,hi,f⟩ := (left hy.symm).flip
    exact ⟨i,hi,.via (.five sh deg hx hy) f⟩
  | @six h y z m n sh deg hy hz ne _ _ left right =>
    obtain ⟨i,hi,f⟩ := (left hy.symm).flip
    obtain ⟨j,hj,g⟩ := (right hz.symm).flip
    exact ⟨_,toll_cost hi hj G y z,.pair sh deg hx hy hz ne f g⟩
  | @seven h y z t sh deg yz _ prior =>
    by_cases active : x ≠ y ∧ x ≠ z
    · exact (prior x hx active.1 active.2 hx.symm).flip.mono (by omega)
    rw [show t + 2 = t + price (G.degree h) by rw [deg]; rfl]
    apply fan geo hx sh (Or.inr (Or.inr deg))
    intro u hu ne skip
    have uy : u ≠ y := by
      rintro rfl
      exact active ⟨ne.symm, by rintro rfl; exact skip yz.symm⟩
    have uz : u ≠ z := by
      rintro rfl
      exact active ⟨by rintro rfl; exact skip yz, ne.symm⟩
    exact (prior u hu uy uz hu.symm).flip
  | raise _ le ih => exact (ih hx).mono le

theorem stops [Finite W] (geo : WheelGeometricDomain.Data R) (S : W → Prop)
    (A : Finset G.Dart) (useStrips : Bool) (t : ℕ) :
    Stops R S A useStrips (fun h => Zone G S A h t) t :=
  fun _ _ z => z.stop geo

end Passage

end
end FourColor.Augment.Local.Port.Dual.Rolling
