import Mettapedia.Combinatorics.WitnessRigidity.TropicalMenuRepeat
import Mettapedia.Combinatorics.WitnessRigidity.TropicalMenuOffsets
import Mettapedia.Combinatorics.WitnessRigidity.PricedControls

/-!
# The common exponential rate of additive-cost representatives and tropical rank
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TropicalMenu
open Finset Priced SpokeFit PatternRate CostDual
open scoped Classical

open Filter Topology
variable {I W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w : I → W} {x : I → X} {q : I → ℝ} {ε : ℝ} {n m k : ℕ}
variable [Fintype W] {b : ℝ}

theorem envelope_of_le {a f : ℕ → ℕ} (e : Envelope a b)
    (low : ∀ i, a i ≤ f i) (up : ∀ i : ℕ, 0 < i → (f i : ℝ) ≤ b^i) : Envelope f b := by
  refine ⟨e.1,up,tendsto_of_tendsto_of_tendsto_of_le_of_le' e.2.2 tendsto_const_nhds ?_ ?_⟩
  · exact Eventually.of_forall fun i => Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (low i)) (by positivity)
  filter_upwards [eventually_gt_atTop 0] with i hi
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) (up i hi) (by positivity : 0 ≤ (i : ℝ)⁻¹)).trans_eq
    (Real.pow_rpow_inv_natCast e.1 hi.ne')

theorem tropical_le (e : Envelope (copies R p) b) (hn : 0 < n) :
    (tropical R p n : ℝ) ≤ b^n := by
  obtain ⟨k,h⟩ := repeated R p n
  apply remove_loss (k := k) (pow_nonneg e.1 _)
  intro d hd
  have cmp : (tropical R p n : ℝ)^d ≤ ((d : ℝ)*k+1)*copies R p (d*n) := by
    exact_mod_cast h d
  rw [← pow_mul, Nat.mul_comm n]
  exact cmp.trans (mul_le_mul_of_nonneg_left (e.2.1 _ (Nat.mul_pos hd hn)) (by positivity))

theorem common (R : W → X → Prop) (p : W → X → ℝ) :
    ∃ b, Envelope (copies R p) b ∧ Envelope (tropical R p) b := by
  have env : ∃ b, Envelope (copies R p) b := by
    by_cases h : ∃ w x, R w x
    · obtain ⟨_,_,e⟩ := h
      refine growth (u := Fintype.card W)
        (fun i => (free_pos e i).trans_le (free_le _)) (super _ _) ?_
      intro i
      simpa only [copies,card_univ,Fintype.card_fun,Fintype.card_fin] using
        (width_le_card (R := repeatTest R i) (p := total p i) (t := univ))
    have z (i : ℕ) (hi : 0 < i) : copies R p i = 0 := by
      obtain ⟨w,x,a⟩ := realize (repeatTest R i) (total p i)
      by_contra ht
      exact h ⟨_,_,a.1 ⟨0,Nat.pos_of_ne_zero ht⟩ ⟨0,hi⟩⟩
    refine ⟨0,le_rfl,fun i hi => by simp [z i hi,zero_pow hi.ne'],?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with i hi
    simp only [root,z i hi,Nat.cast_zero,Real.zero_rpow (by positivity : (i : ℝ)⁻¹ ≠ 0)]
  obtain ⟨b,e⟩ := env
  exact ⟨b,e,envelope_of_le e (fun _ => base_bound) (fun _ => tropical_le e)⟩

theorem adjusted_total (p : W → X → ℝ) (u : W → ℝ) (v : X → ℝ) (n : ℕ) :
    tropical R (fun a b => p a b + u a + v b) n = tropical R p n := by
  unfold tropical
  have eq : total (fun a b => p a b + u a + v b) n =
      fun a b => total p n a b + (∑ i, u (a i)) + ∑ i, v (b i) := by
    ext; simp [total,sum_add_distrib]
  rw [eq]
  exact offsets (p := total p n) (R := repeatTest R n) (fun a => ∑ i, u (a i)) (fun b => ∑ i, v (b i))

theorem invariant (e : Envelope (copies R p) b) (u : W → ℝ) (v : X → ℝ) :
    Envelope (copies R (fun a b => p a b + u a + v b)) b := by
  obtain ⟨c,f,g⟩ := common R (fun a b => p a b + u a + v b)
  have t : Envelope (tropical R p) b :=
    envelope_of_le e (fun _ => base_bound) (fun _ => tropical_le e)
  rw [funext (adjusted_total (R := R) p u v)] at g
  exact (tendsto_nhds_unique g.2.2 t.2.2) ▸ f

end Mettapedia.Combinatorics.WitnessRigidity.TropicalMenu
