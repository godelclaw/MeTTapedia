import MettapediaFourColor.StraightPoleShared

/-!
# Splitting the two units at each pentagon
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

open Port.Height.Flood

open Classical in
def owners (G : SimpleGraph W) [G.LocallyFinite] [Fintype W] (p : W) :=
  (LargeFaces G).filter fun v => p ∈ rim_fives G v

def share (G : SimpleGraph W) [G.LocallyFinite] [Fintype W] (p : W) :=
  if 2 ≤ (owners G p).card then 1 else 2

variable [Fintype W] {v w p : W}

open Classical in
theorem mem_owners (high : 7 ≤ G.degree v) (vp : G.Adj v p) (dp : G.degree p = 5) :
    v ∈ owners G p :=
  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,high⟩,
    Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr vp,dp⟩⟩

theorem flip_sum :
    (∑ p ∈ Fives G, (owners G p).card * share G p) =
      ∑ v ∈ LargeFaces G, ∑ p ∈ rim_fives G v, share G p := by
  classical
  calc
    _ = ∑ p ∈ Fives G, ∑ v ∈ LargeFaces G,
        if p ∈ rim_fives G v then share G p else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
      rfl
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_filter]
      have eq : ((Fives G).filter fun p => p ∈ rim_fives G v) = rim_fives G v := by
        ext p
        rw [Finset.mem_filter,and_iff_right_of_imp]
        intro h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
      rw [eq]

variable (geo : WheelGeometricDomain.Data R) (cov : Covered G)
  (pairs : PairedOnly G)
include geo cov pairs

omit geo cov pairs in
theorem covered_total (touch : ∀ a, G.degree a = 5 → Touch G a) :
    2 * (Fives G).card ≤ ∑ v ∈ LargeFaces G, ∑ p ∈ rim_fives G v, share G p := by
  rw [← flip_sum]
  have pay (p) (h : p ∈ Fives G) : 2 ≤ (owners G p).card * share G p := by
    have d : G.degree p = 5 := (Finset.mem_filter.mp h).2
    obtain ⟨v,e,a⟩ := touch p d
    have pos := Finset.card_pos.mpr (show (owners G p).Nonempty from
      ⟨v,mem_owners a e.symm d⟩)
    unfold share
    split <;> omega
  have t := Finset.sum_le_sum (s := Fives G) pay
  rwa [Finset.sum_const,smul_eq_mul,mul_comm] at t

theorem pentagon_total :
    2 * (Fives G).card ≤ ∑ v ∈ LargeFaces G, ∑ p ∈ rim_fives G v, share G p :=
  covered_total (fun _ => all_touch geo cov pairs)

omit pairs in
theorem single_total (noFork : ¬Fork G v) (sparse : Sparse G)
    (high : 7 ≤ G.degree v) (bad : ¬Seven G v) :
    (∑ p ∈ rim_fives G v, share G p) + 12 ≤ 2 * G.degree v := by
  rcases single_price geo cov noFork sparse high bad with price|⟨few,w,t,both⟩
  · have h := Finset.sum_le_sum (s := rim_fives G v) (fun p _ =>
      show share G p ≤ 2 by unfold share; split <;> omega)
    rw [Finset.sum_const,smul_eq_mul] at h
    omega
  have cost (p) (a : p ∈ rim_fives G v) : share G p ≤ 1 := by
    obtain ⟨b,d⟩ := Finset.mem_filter.mp a
    have h : 1 < (owners G p).card := Finset.one_lt_card_iff.mpr ⟨v,w,
      mem_owners high ((G.mem_neighborFinset _ _).mp b) d,
      mem_owners t.2.1 (both p a) d,t.1⟩
    exact (ite_eq_left (show 2 ≤ (owners G p).card from h) :
      share G p = 1).le
  have h := Finset.sum_le_sum (s := rim_fives G v) cost
  rw [Finset.sum_const,smul_eq_mul] at h
  omega

theorem rim_total (sparse : Sparse G) (high : 7 ≤ G.degree v) (bad : ¬Seven G v) :
    (∑ p ∈ rim_fives G v, share G p) + 12 ≤ 2 * G.degree v :=
  single_total geo cov (pairs v high) sparse high bad

end
end FourColor.Augment.Local.Straight.Surround
