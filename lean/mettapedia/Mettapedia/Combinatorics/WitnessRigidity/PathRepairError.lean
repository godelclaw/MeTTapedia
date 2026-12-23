import Mettapedia.Combinatorics.WitnessRigidity.PathRepairObservation

/-!
# The last reading measures the total absolute drift
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical
open JointTest LayerTransport DiagonalRepair ObservationLaw
variable {n m k b h : ℕ} {u v : DiagonalRepair.State n} {x y : Clock}


def discrepancy (m : ℕ) (u : DiagonalRepair.State n) (t : Label n) :=
  |(m:ℝ) * (mass u.1 link t - mass u.2 link t)|

def loss (m : ℕ) (u : DiagonalRepair.State n) :=
  (∑ t, discrepancy m u t) / 2

theorem abscast (a : ℤ) : (a.natAbs:ℝ) = |(a:ℝ)| := by
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

theorem Encodes.gap (h : Encodes m u x) (i : Fin n) (a : Bool) :
    discrepancy m u (.inl (i,a)) = (drift x i.val).natAbs := by
  have hh (l : Level n) (a : Bool) (t : Fin 3) := h l a t
  unfold discrepancy
  rw [link_mass,link_mass,abscast,drift,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  have h₀ := hh i.castSucc a 0
  have h₁ := hh i.castSucc a 1
  have h₂ := hh i.succ (!a) 2
  cases a <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,
    change,Fin.val_castSucc,Fin.val_succ] at h₀ h₁ h₂ ⊢
  · rw [← abs_neg ((x (i.val+1):ℝ)-_)]
    congr 1
    linarith
  congr 1
  linarith

theorem Encodes.ends (h : Encodes m u x) (l : Level n) (t : Fin 3) :
    discrepancy m u (.inr (l,t)) = 0 := by
  have he := h l true t
  have hh := h l false t
  simp only [change,Bool.false_eq_true,↓reduceIte] at he hh
  rw [discrepancy,end_mass,end_mass,abs_eq_zero]
  split_ifs <;> linarith

theorem Encodes.price (h : Encodes m u x) : loss m u = bill n x := by
  rw [loss,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type,bill,
    ← Fin.sum_univ_eq_sum_range]
  simp only [Fintype.sum_bool,h.gap,h.ends,sum_const_zero,add_zero,sum_add_distrib,
    Nat.cast_sum]
  ring

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
