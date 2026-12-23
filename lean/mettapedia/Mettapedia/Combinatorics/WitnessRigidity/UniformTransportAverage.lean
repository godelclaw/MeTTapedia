import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportWindow

/-!
# Averaging all windows of a permutation preserves the marginals
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
open Finset JointTest TreeTransport
open scoped Classical


variable {X Y I : Type*} [Fintype I] {m : ℕ}

theorem count_windows (m : ℕ) (σ : Equiv.Perm I) (f : I → X) :
    (∑ z, tally (fun i : Fin m => f ((σ^[i.val]) z))) = (m : ℝ) • tally f := by
  unfold tally
  rw [sum_comm]
  have he (i : Fin m) : (∑ z, atom (f ((σ^[i.val]) z)) 1) = ∑ z, atom (f z) 1 :=
    (Equiv.ofBijective _ (σ.bijective.iterate i.val)).sum_comp (fun z => atom (f z) 1)
  simp_rw [he,sum_const,card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]

theorem sum_windows (m : ℕ) (σ : Equiv.Perm I) (f : I → ℝ) :
    (∑ z, ∑ i : Fin m, f ((σ^[i.val]) z)) = (m : ℝ) * ∑ z, f z := by
  rw [sum_comm]
  have he (i : Fin m) : (∑ z, f ((σ^[i.val]) z)) = ∑ z, f z :=
    (Equiv.ofBijective _ (σ.bijective.iterate i.val)).sum_comp f
  simp [he]

variable [Fintype X] [Fintype Y]

theorem sum_plans {p : I → X → ℝ} {q : I → Y → ℝ} {π : I → X × Y → ℝ}
    (h : ∀ i, Joint (p i) (q i) (π i)) :
    Joint (∑ i, p i) (∑ i, q i) (∑ i, π i) := by
  constructor
  · intro z
    rw [Finset.sum_apply]
    exact sum_nonneg fun i _ => (h i).nn z
  · intro x
    simp only [Finset.sum_apply]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => (h i).row x
  intro y
  simp only [Finset.sum_apply]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (h i).col y

theorem cost_sum_plans (π : I → X × Y → ℝ) (c : X → Y → ℝ) :
    cost (∑ i, π i) c = ∑ i, cost (π i) c := by
  simp only [cost,mean,Finset.sum_apply,sum_mul]
  rw [sum_comm]

variable {c d e : X → Y → ℝ} {R K : ℝ}

theorem Tested.aggregate (h : Tested c d e m K) (hm : 0 < m) (he : Swing e R)
    (f : I → X) (g : I → Y) (σ : Equiv.Perm I) :
    ∃ π, Joint (tally f) (tally g) π ∧ cost π c ≤
      (∑ z, d (f z) (g z)) + (∑ z, e (f (σ z)) (g z)) +
        (K + R/m)*Fintype.card I := by
  choose π hπ hu using h.window hm he f g σ
  have hn : (0:ℝ) < m := by positivity
  have hj := sum_plans hπ
  rw [count_windows,count_windows] at hj
  have hk := scale hj (inv_nonneg.mpr hn.le)
  simp only [smul_smul,inv_mul_cancel₀ hn.ne',one_smul] at hk
  refine ⟨_,hk,?_⟩
  rw [cost_scale,cost_sum_plans,inv_mul_le_iff₀ hn]
  apply le_trans (sum_le_sum (s := univ) (fun z _ => hu z))
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  rw [sum_windows m σ (fun z => d (f z) (g z)),sum_windows m σ (fun z => e (f (σ z)) (g z))]
  apply le_of_eq
  field_simp
  ring


end Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
