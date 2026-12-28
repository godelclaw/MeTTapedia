import MettapediaFourColor.StraightPoleSevenFloor

/-!
# The two ends of a low run carry extra weight
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c d u : W}

open Port.Wheel
variable {n : ℕ}

def elevated (p : ℕ) : ℕ := if 7 ≤ p then 1 else 0

def endpoint (p y q : ℕ) : ℕ :=
  if y < 7 ∧ (7 ≤ p ∨ 7 ≤ q) then 1 else 0

/-- Only a transition between five and six needs a transfer. -/
def send (p y : ℕ) : ℕ := if p = 5 ∧ y = 6 then 10 else 0

theorem credit_at (p y q : ℕ) (lp : 5 ≤ p) (ly : 5 ≤ y) (lq : 5 ≤ q) :
    10 + 20 * elevated y + 5 * endpoint p y q + send p y + send q y ≤
      3 * floorPay p y q + send y p + send y q := by
  have test : ∀ i j k : Fin 3,
      let a := i.val+5
      let b := j.val+5
      let c := k.val+5
      10 + 20 * elevated b + 5 * endpoint a b c + send a b + send c b ≤
        3 * floorPay a b c + send b a + send b c := by decide +kernel
  let ix (t : ℕ) : Fin 3 := ⟨min 7 t - 5,by omega⟩
  have eq {t : ℕ} (h : 5 ≤ t) : (ix t).val + 5 = min 7 t :=
    Nat.sub_add_cancel (le_min (by decide) h)
  simpa only [eq lp,eq ly,eq lq,floor_cap,send,endpoint,elevated,
    show ∀ x : ℕ, 7 ≤ min 7 x ↔ 7 ≤ x by omega,
    show ∀ x : ℕ, min 7 x < 7 ↔ x < 7 by omega,
    show ∀ x : ℕ, min 7 x = 5 ↔ x = 5 by omega,
    show ∀ x : ℕ, min 7 x = 6 ↔ x = 6 by omega] using test (ix p) (ix y) (ix q)

def peaks (f : Index n → ℕ) := ∑ i, elevated (f i)

def runEnds (f : Index n → ℕ) := ∑ i, endpoint (f i) (f (i+1)) (f (i+1+1))

theorem credit_rim (f : Index n → ℕ) (lo : ∀ i, 5 ≤ f i) :
    10 * (n+5) + 20 * peaks f + 5 * runEnds f ≤ 3 * floorSum f := by
  have rot (u : Index n → ℕ) : (∑ i, u (i + 1)) = ∑ i, u i :=
    Equiv.sum_comp (Equiv.addRight (1 : Index n)) u
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    credit_at (f i) (f (i+1)) (f (i+1+1)) (lo _) (lo _) (lo _)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,rot (fun i => elevated (f i)),
    rot (fun i => send (f i) (f (i+1))),rot (fun i => send (f (i+1)) (f i)),
    Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_fin] at h
  unfold peaks runEnds floorSum
  omega

end
end FourColor.Augment.Local.Straight.Surround
