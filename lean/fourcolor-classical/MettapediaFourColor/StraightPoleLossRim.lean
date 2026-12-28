import MettapediaFourColor.StraightPoleLossBudget
import MettapediaFourColor.StraightPoleAllowance

/-!
# A local inequality charging three units per rim position
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

/-- A low vertex flanked by two pentagons on a large rim
has another large neighbour. -/
def Protected (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ ⦃v p y q⦄, 7 ≤ G.degree v →
    G.Adj v p → G.Adj v y → G.Adj v q → G.Adj y p → G.Adj y q → p ≠ q →
    G.degree p = 5 → G.degree y ≤ 6 → G.degree q = 5 → JointAt G y

def pent (G : SimpleGraph W) [G.LocallyFinite] (p : W) := if G.degree p = 5 then 1 else 0

omit [Finite W] in
theorem loss_window (guard : Protected G) (high : 7 ≤ G.degree v)
    (vp : G.Adj v p) (vy : G.Adj v y) (vq : G.Adj v q)
    (yp : G.Adj y p) (yq : G.Adj y q) (ne : p ≠ q) :
    3 + 3 * pent G p + 3 * pent G q ≤ loss G y + 6 * pent G y := by
  classical
  have t := guard high vp vy vq yp yq ne
  unfold loss slot pent
  split_ifs <;> first | omega | exact (by exfalso; apply ‹¬JointAt G y›; apply t <;> omega)

include geo in
theorem loss_rim (guard : Protected G) (high : 7 ≤ G.degree v) :
    3 * G.degree v ≤ losses G v := by
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := v)).mp (by omega)
  let d : G.Dart := ⟨(v,x),e⟩
  let n := G.degree v - 5
  have deg : G.degree v = n + 5 := (Nat.sub_add_cancel (by omega)).symm
  let z : Index n → W := petal R d
  let f (i) := pent G (z i)
  let l (i) := loss G (z i)
  have adj := petal_edge_iff R d geo.cyclic (n := n) deg geo.triangular geo.triangle_facial
  have near (i) : G.Adj v (z i) := petal_adjacent R d i
  have edge (i) : G.Adj (z i) (z (i + 1)) := (adj _ _).mpr (.inl rfl)
  have inj := petal_injective R d geo.cyclic (n := n) deg
  have window (i) : 3 + 3 * f i + 3 * f (i + 1 + 1) ≤ l (i + 1) + 6 * f (i + 1) := by
    refine loss_window guard high (near i) (near _) (near _) (edge i).symm (edge _) ?_
    have h := steps (i+1)
    rw [add_sub_cancel_right] at h
    exact fun eq => h (inj eq)
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ => window i
  have rot (w : Index n → ℕ) : (∑ i, w (i + 1)) = ∑ i, w i :=
    Equiv.sum_comp (Equiv.addRight (1 : Index n)) w
  have read : losses G v = ∑ i, l i := sum_petals (R := R) d deg geo.cyclic _
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    rot (fun i => f (i+1)),rot f,Finset.sum_add_distrib,rot l,← Finset.mul_sum,rot f,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_fin] at b
  omega

end
end FourColor.Augment.Local.Straight.Surround
