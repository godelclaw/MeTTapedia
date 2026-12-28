import MettapediaFourColor.StraightPoleTripleSurplus

/-!
# Lower bounds read from three consecutive degrees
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

open Port.Wheel Parallel.Ternary
variable {n : ℕ}

/-- At a neighbour of another large vertex both centres pay.
Two pentagonal flanks also force sharing. -/
def floorPay (p y q : ℕ) : ℕ :=
  if 7 ≤ y then 10
  else if y = 5 then
    if 7 ≤ p ∨ 7 ≤ q ∨ (p = 5 ∧ q = 5) then 5 else 0
  else if p = 5 ∧ q = 5 then 10
  else if 7 ≤ p ∨ 7 ≤ q then 9
  else if p = 5 ∨ q = 5 then 8 else 6

def floorSum (f : Index n → ℕ) :=
  ∑ i, floorPay (f i) (f (i+1)) (f (i+1+1))

include geo in
theorem floor_at (cov : Covered G) (guard : Protected G) (high : 7 ≤ G.degree a)
    (ap : G.Adj a p) (ay : G.Adj a y) (aq : G.Adj a q) (ne : p ≠ q)
    (yp : G.Adj y p) (yq : G.Adj y q) :
    floorPay (G.degree p) (G.degree y) (G.degree q) ≤ save G y := by
  have large (h : 7 ≤ G.degree p ∨ 7 ≤ G.degree q) : JointAt G y := by
    rcases h with h|h
    · exact ⟨_,_,ap.ne,ay.symm,high,yp,h⟩
    exact ⟨_,_,aq.ne,ay.symm,high,yq,h⟩
  have base := save_at geo cov guard high ap ay aq yp yq ne
  unfold floorPay
  split
  · next h => exact (full_loss h).ge.trans loss_le_save
  split
  · next h =>
      split
      · next t =>
          apply le_trans (joint_loss _) loss_le_save
          rcases t with t|t|⟨l,r⟩
          · exact large (.inl t)
          · exact large (.inr t)
          exact guard high ap ay aq yp yq ne l (by omega) r
      exact Nat.zero_le _
  have bound := base.2.2.2.1 (by unfold pent; split <;> first | contradiction | rfl)
  unfold pent at bound
  split
  · split_ifs at bound <;> omega
  split
  · next h =>
      have j := large h
      apply le_trans _ loss_le_save
      unfold loss slot
      split_ifs <;> omega
  split_ifs at * <;> omega

def FloorControl (f l : Index n → ℕ) (s : ℕ) :=
  floorSum f ≤ s ∧ ∀ i, l (i+1) + floorSum f ≤ s + floorPay (f i) (f (i+1)) (f (i+1+1))

theorem floor_control {f l : Index n → ℕ}
    (b : ∀ i, floorPay (f i) (f (i+1)) (f (i+1+1)) ≤ l (i+1)) :
    FloorControl f l (∑ i, l (i+1)) := by
  refine ⟨Finset.sum_le_sum fun i _ => b i,?_⟩
  intro i
  let k := fun j => floorPay (f j) (f (j+1)) (f (j+1+1))
  have sub : ∑ j ∈ Finset.univ.erase i, k j ≤ ∑ j ∈ Finset.univ.erase i, l (j+1) :=
    Finset.sum_le_sum fun j _ => b j
  change l (i+1) + ∑ j, k j ≤ (∑ j, l (j+1)) + k i
  rw [← Finset.add_sum_erase _ k (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => l (j+1)) (Finset.mem_univ i)]
  omega

include geo in
theorem floor_rim (cov : Covered G) (guard : Protected G) (e : G.Dart)
    (deg : G.degree e.fst = n + 5) (high : 7 ≤ G.degree e.fst) :
    FloorControl (n := n) (fun i => G.degree (petal R e (-i)))
      (fun i => save G (petal R e (-i))) (saved G e.fst) := by
  let z (i : Index n) := petal R e (-i)
  have read : saved G e.fst = ∑ i, save G (z (i+1)) := by
    rw [saved,sum_petals (R := R) e deg geo.cyclic (save G)]
    exact (Equiv.sum_comp ((Equiv.addRight (1 : Index n)).trans (Equiv.neg _))
      (fun i => save G (petal R e i))).symm
  have near (i) : G.Adj e.fst (z i) := petal_adjacent R e _
  have edge (i) : G.Adj (z i) (z (i+1)) :=
    (petal_edge_iff R e geo.cyclic deg geo.triangular geo.triangle_facial _ _).mpr
      (.inr (by abel))
  rw [read]
  apply floor_control
  intro i
  refine floor_at geo cov guard high (near i) (near _) (near _) ?_ (edge _).symm (edge _)
  have step := steps (i+1)
  rw [add_sub_cancel_right] at step
  exact fun h => step (neg_injective (petal_injective R e geo.cyclic deg h))

end
end FourColor.Augment.Local.Straight.Surround
