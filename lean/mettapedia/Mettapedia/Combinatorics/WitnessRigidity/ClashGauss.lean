import Mettapedia.Combinatorics.WitnessRigidity.ClashRadical

/-!
# An integral formula for the squared size of a quadratic sum
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Energy
variable {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [Fintype Y] {Q : X × Y → F}

theorem difference_sum (q : Quadratic Q) (x : X) (d : Y)
    [Decidable (d ∈ radical q)] :
    (∑ a, tr (family Q x (a+d) - family Q x (a-d))) =
    if d ∈ radical q then (Fintype.card Y : ℤ) * tr (delta q x d) else 0 := by
  simp_rw [delta_eq q]
  by_cases b : d ∈ radical q
  · have g : second q d = 0 := LinearMap.mem_ker.mp b
    simp [b,g]
  simp only [b,↓reduceIte,sub_eq_add_neg]
  have ne : second q d ≠ 0 := by simpa [radical] using b
  obtain ⟨a,n⟩ := DFunLike.ne_iff.mp ne
  exact vanish (fun a => -second q d a) (by intro s t; simp [add_comm])
    ⟨a,neg_ne_zero.mpr n⟩ _

theorem on_radical (q : Quadratic Q) [Fintype (radical q)] (x : X) :
    corr (family Q x) (family Q x) =
    Fintype.card Y * ∑ d : radical q, tr (delta q x d.val) := by
  classical
  unfold corr
  rw [← Fintype.sum_prod_type (fun p : Y × Y => tr (family Q x p.1 - family Q x p.2)),
    ← Equiv.sum_comp (chord Y),Fintype.sum_prod_type]
  simp only [chord,Equiv.coe_fn_mk,difference_sum q]
  rw [← sum_filter,sum_subtype (p := fun d => d ∈ radical q) _ (fun d => by simp),mul_sum]

theorem constant (q : Quadratic Q) [Fintype (radical q)] [DecidableEq (Vec (radical q))] (x : X) :
    corr (family Q x) (family Q x) =
      if readX q x = offset q then (Fintype.card Y : ℤ) * Fintype.card (radical q) * 2
      else 0 := by
  rw [on_radical q]
  have k (d : radical q) : delta q x d.val = offset q d - readX q x d := rfl
  by_cases g : readX q x = offset q
  · simp [k,g,tr,mul_assoc]
  simp only [g,↓reduceIte]
  obtain ⟨d,n⟩ := Function.ne_iff.mp g
  have v := vanish (fun d : radical q => delta q x d.val)
    (fun a b => delta_add q x a.val b.val)
    ⟨d,by rw [k]; exact sub_ne_zero.mpr n.symm⟩ 0
  simpa only [zero_add] using congrArg (fun z : ℤ => (Fintype.card Y : ℤ) * z)
    v |>.trans (mul_zero _)

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
