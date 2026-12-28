import MettapediaFourColor.StraightPoleSpare

/-!
# Summing both estimates around a cyclic rim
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

def margin {n : ℕ} (f l : Index n → ℕ) (i : Index n) :=
  spare (f i) (f (i+1)) (f (i+1+1)) (l (i+1))

def Windows {n : ℕ} (f l : Index n → ℕ) :=
  ∀ i, LocalSave (f i) (f (i+1)) (f (i+1+1)) (l (i+1))

theorem Windows.totals {n : ℕ} {f l : Index n → ℕ} (w : Windows f l) :
    10 * (n + 5) + (∑ i, margin f l i) = 3 * ∑ i, l i ∧
    6 * (n + 5) ≤ (∑ i, l i) + 4 * (∑ i, f i) := by
  have rot (u : Index n → ℕ) : (∑ i, u (i + 1)) = ∑ i, u i :=
    Equiv.sum_comp (Equiv.addRight (1 : Index n)) u
  have a := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => (w i).basic.1
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ => (w i).basic.2.1
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,rot (fun i => f (i+1)),
    rot f,rot l,Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_fin] at a b
  unfold margin
  omega

theorem Windows.tight {n : ℕ} {f l : Index n → ℕ} (w : Windows f l)
    (low : 3 * (∑ i, l i) ≤ 10 * (n + 5)) (i : Index n) :
    f i + f (i+1) + f (i+1+1) = 2 := by
  have b := w.totals.1
  have a := Finset.single_le_sum (f := margin f l) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  apply (w i).basic.2.2
  change margin f l i = 0
  omega

include geo in
theorem rim_windows (cov : Covered G) (guard : Protected G)
    {n : ℕ} (d : G.Dart) (deg : G.degree d.fst = n + 5) (high : 7 ≤ G.degree d.fst) :
    Windows (n := n) (fun i => pent G (petal R d i)) (fun i => save G (petal R d i)) := by
  let z : Index n → W := petal R d
  have adj := petal_edge_iff R d geo.cyclic (n := n) deg geo.triangular geo.triangle_facial
  have near (i) : G.Adj d.fst (z i) := petal_adjacent R d i
  have edge (i) : G.Adj (z i) (z (i + 1)) := (adj _ _).mpr (.inl rfl)
  have inj := petal_injective R d geo.cyclic (n := n) deg
  intro i
  refine save_at geo cov guard high (near i) (near _) (near _) (edge i).symm (edge _) ?_
  have h := steps (i+1)
  rw [add_sub_cancel_right] at h
  exact fun eq => h (inj eq)

end
end FourColor.Augment.Local.Straight.Surround
