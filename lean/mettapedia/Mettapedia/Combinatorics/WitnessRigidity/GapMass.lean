import Mettapedia.Combinatorics.WitnessRigidity.GapVolume
import Mettapedia.Combinatorics.WitnessRigidity.GapReversals

/-!
# A probability bound for histories with a common matching
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RereadGap
open Finset CrossRead CrossMass
open scoped Classical

noncomputable section

variable {I A B J : Type*}
variable {L : Reader I A} {R : Reader I B} {E : A → B → Prop} {edge : I → I → Prop}
variable {p : Bits I → A} {s : Bits I → B} {w m : Bits I → ℝ}
variable {x y z : Bits I} {a : A} {b : B} {g : ℕ}
variable [Fintype I] [Fintype J] {u v c : J → I}
variable {t : ℝ} {D k : ℕ}

theorem image_mass {X Y : Type*} [DecidableEq Y] (S : Finset X) (T : Finset Y)
    (f : X → Y) (w : X → ℝ) (m : Y → ℝ) (C : ℝ)
    (hf : ∀ i ∈ S, f i ∈ T) (hw : ∀ i ∈ S, w i ≤ m (f i)) (hp : ∀ j, 0 ≤ m j)
    (hc : ∀ j ∈ T, ((S.filter fun i => f i = j).card : ℝ) ≤ C) :
    (∑ i ∈ S, w i) ≤ C * ∑ j ∈ T, m j := by
  rw [← sum_fiberwise_of_maps_to hf, mul_sum]
  apply sum_le_sum
  intro j hj
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hc j hj) (hp j))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨hs,he⟩ := mem_filter.mp hi
  exact (hw i hs).trans_eq (congrArg m he)

omit [Fintype J] in
theorem quiet_cost (hp : Pairs u v) (hm : Distribution m)
    (hr : ∀ j, Reversible m (u j) (v j) t) (ht : 0 ≤ t) (S : Finset J) :
    (∑ y, m y * ∏ j ∈ S, Quiet (u j) y) ≤ t^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [hm.total]
  | @insert j S hj ih =>
    rw [card_insert_of_notMem hj,pow_succ']
    simp_rw [prod_insert hj]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih ht)
    apply (hr j).chance
    · exact fun _ => prod_nonneg fun _ _ => by unfold Quiet; split <;> simp
    · intro x y he
      apply prod_congr rfl
      intro i hi
      have hn : i ≠ j := by rintro rfl; contradiction
      simp only [Quiet,he _ (hp.1.ne hn) (hp.2.2 i j)]

theorem quiet_all (hp : Pairs u v) (hm : Distribution m)
    (hr : ∀ j, Reversible m (u j) (v j) t) (ht : 0 ≤ t) :
    ∑ y ∈ univ.filter (fun y : Bits I => ∀ j, y (u j) = false), m y ≤ t^Fintype.card J := by
  refine le_trans ?_ ((quiet_cost hp hm hr ht univ).trans_eq (by rw [card_univ]))
  rw [sum_filter]
  apply sum_le_sum
  intro y _
  split
  · next hy => simp [Quiet,hy]
  · exact mul_nonneg (hm.pos y) (prod_nonneg fun _ _ => by unfold Quiet; split <;> simp)

theorem Safe.partner_mass (h : Safe edge g L R E) (hs : Separate L R E)
    (hf : ∀ z, w z ≠ 0 → Paired L R p s z)
    (hmat : Matching edge L R (p x) (s x) u v)
    (hr : ∀ j, Reversible m (u j) (v j) t) (ht : 0 ≤ t)
    (hm : Distribution m) (hw : ∀ y, w y ≤ m y) (hp : ∀ y, 0 ≤ w y)
    (hd : 0 < D) (hn : Fintype.card I ≤ 2*D*k) (hg : 8*D*g ≤ k) :
    (∑ y, if Partners E p s w x y then w y else 0) ≤ 2^(2*k) * t^Fintype.card J := by
  let S := univ.filter (Partners E p s w x)
  have he (y) (hy : y ∈ S) : Partners E p s w x y ∧ m y ≠ 0 := by
    have hh := (mem_filter.mp hy).2
    exact ⟨hh,((lt_of_le_of_ne (hp y) (Ne.symm hh.1)).trans_le (hw y)).ne'⟩
  have ha (y) (hy : y ∈ S) := orient hmat.separate hr (he y hy).2 univ
  choose! f hf' ho using ha
  rw [← sum_filter]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (quiet_all hmat.separate hm hr ht)
    (by positivity : 0 ≤ (2:ℝ)^(2*k)))
  refine image_mass S _ f w m _ ?_ ?_ hm.pos ?_
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _,fun j => ((ho y hy).1 j (mem_univ _)).1⟩
  · intro y hy
    exact (hw y).trans_eq (hf' y hy).symm
  · intro z _
    have hj := (Fintype.card_le_of_injective u hmat.separate.1).trans hn
    refine le_trans ?_ (volume hd hj hg)
    apply Nat.cast_le.mpr
    apply h.multiplicity hs hf hmat hr (a := z)
    intro y hy
    obtain ⟨hy',heq⟩ := mem_filter.mp hy
    rw [← heq]
    exact ⟨(he y hy').1,(he y hy').2,ho y hy'⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.RereadGap
