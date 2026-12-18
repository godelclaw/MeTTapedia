import Mettapedia.Combinatorics.PolymerGas.CoverBox

/-!
# Weighted attachment after projection to a coarser torus

A cover on the fine torus supplies both the geometric weight and the
per-site reserve needed for logarithmic regrouping. The incidence factor
applies to the smallness test on all labels. A designated family of
inherited labels is charged directly, without that incidence factor.
-/

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Mettapedia.Combinatorics.PolymerGas.CoverBox

variable {d b : ℕ} [NeZero b] {n : Fin d → ℕ} [∀ i, NeZero (n i)]
  {r s t k : ℕ} {a γ : ℝ} (z : Fine b n)

/-- Project and include the reads within t coarse sites. -/
def project (t : ℕ) (S : Finset (Fine b n)) :=
  S.biUnion fun x => box t (cell z x)

omit [NeZero b] [∀ i, NeZero (n i)] in
theorem project_nonempty {S : Finset (Fine b n)} (h : S.Nonempty) :
    (project z t S).Nonempty := by
  obtain ⟨x, hx⟩ := h
  exact ⟨_, mem_biUnion.mpr ⟨x, hx, center t (cell z x)⟩⟩

def weight (r : ℕ) (a : ℝ) (S : Finset (Torus n)) : ℝ :=
  Real.exp (a * coverSize (box r) S)

/-- Price per root for projection and two units of cover exponent. -/
def overhead (d k : ℕ) (a : ℝ) : ℝ :=
  Real.exp ((a + 2) * ((2^d)^k : ℕ))

/-- The extra factor from summing all possible fine sites at a coarse hit. -/
def conversion (d b t k : ℕ) (a : ℝ) : ℝ :=
  (((2*t+1)^d * b^d : ℕ) : ℝ) * overhead d k a

private theorem scale_cost {u v h : ℕ} (ha : 0 ≤ a)
    (hu : b * u ≤ (b + 2 * (v - 1)) * h)
    (hγ : 2 * (a + 2) * h ≤ b * γ) :
    (a + 2) * u ≤ (a + 2) * h + γ * v := by
  have hh : (b : ℝ) * u ≤ (b + 2 * (v : ℝ)) * h := by
    exact_mod_cast hu.trans (Nat.mul_le_mul_right h
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.sub_le v 1)) b))
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < b by exact_mod_cast NeZero.pos b)).mp
  calc
    _ = (a + 2) * ((b : ℝ) * u) := by ring
    _ ≤ (a + 2) * ((b + 2 * (v : ℝ)) * h) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = (b : ℝ) * ((a + 2) * h) + 2 * (a + 2) * h * v := by ring
    _ ≤ (b : ℝ) * ((a + 2) * h) + b * γ * v :=
      add_le_add_right (mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg v)) _
    _ = _ := by ring

/-- Only the part of the exponent proportional to the incoming cover
size needs to be paid by the incoming weight. -/
theorem project_price (hr : 0 < r) (hs : 0 < s) (ht : 3*r+t ≤ 2^k*s)
    (ha : 0 ≤ a) (hγ : 2 * (a + 2) * ((2^d)^k : ℕ) ≤ b * γ)
    {σ : ℝ} (hσ : 0 ≤ σ) (hσ' : ((2*s+1)^d : ℕ) * σ ≤ (2 : ℝ))
    (S : Finset (Fine b n)) {p : ℝ} (hp : 0 ≤ p) :
    weight s a (project z t S) * p * Real.exp ((project z t S).card * σ) ≤
      overhead d k a * (weight r γ S * p) := by
  let U := project z t S
  have hv : (U.card : ℝ) * σ ≤ 2 * coverSize (box s) U := by
    calc
      _ ≤ ((coverSize (box s) U : ℝ) * ((2*s+1)^d : ℕ)) * σ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast volume hs U) hσ
      _ ≤ _ := by
        rw [mul_assoc, mul_comm (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left hσ' (Nat.cast_nonneg _)
  have h := scale_cost ha (projection z hr hs ht S) hγ
  rw [weight, weight, overhead, mul_right_comm, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ hp
  apply Real.exp_le_exp.mpr
  apply le_trans _ h
  change a * (coverSize (box s) U : ℝ) + U.card * σ ≤ (a + 2) * coverSize (box s) U
  rw [add_mul]
  exact add_le_add_right hv _

theorem project_hit {I : Type*} (L : Finset I) (f : I → Finset (Fine b n))
    (hr : 0 < r) (hs : 0 < s) (ht : 3*r+t ≤ 2^k*s)
    (ha : 0 ≤ a) (hγ : 2 * (a + 2) * ((2^d)^k : ℕ) ≤ b * γ)
    {σ : ℝ} (hσ : 0 ≤ σ) (hσ' : ((2*s+1)^d : ℕ) * σ ≤ (2 : ℝ))
    {P : I → ℝ} (hp : ∀ i ∈ L, 0 ≤ P i) {δ : ℝ} (hd : 0 ≤ δ)
    (hit : ∀ x, ∑ i ∈ L with x ∈ f i, weight r γ (f i) * P i ≤ δ) (y : Torus n) :
    ∑ i ∈ L with y ∈ project z t (f i),
      weight s a (project z t (f i)) * P i * Real.exp ((project z t (f i)).card * σ) ≤
      conversion d b t k a * δ := by
  let X := univ.filter (fun x => y ∈ box t (cell z x))
  have ho : 0 ≤ overhead d k a := (Real.exp_pos _).le
  apply le_trans (sum_le_sum (fun i hi => project_price z hr hs ht ha hγ hσ hσ' (f i)
    (hp i (mem_filter.mp hi).1)))
  rw [← mul_sum, conversion, mul_comm _ (overhead d k a), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ho
  have hn (i) (hi : i ∈ L) := mul_nonneg (show 0 ≤ weight r γ (f i) from (Real.exp_pos _).le)
    (hp i hi)
  apply (sum_le_of_hits _ X (fun i x => x ∈ f i)
    (fun i hi => hn i (mem_filter.mp hi).1) ?_).trans
  · apply le_trans (b := ∑ _x ∈ X, δ)
    · apply sum_le_sum
      intro x _
      exact le_trans (sum_le_sum_of_subset_of_nonneg
        (fun i hi => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩)
        (fun i hi _ => hn i (mem_filter.mp hi).1)) (hit x)
    · rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast incidence z y t) hd
  · intro i hi
    obtain ⟨x, hx, hy⟩ := mem_biUnion.mp (mem_filter.mp hi).2
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, hy⟩, hx⟩

variable {C A R : Type*} [Fintype R] [DecidableEq R]
    (G : CoverGas A (Fine b n) C) (f : R → Finset (Fine b n))

/-- Hard exclusions and interactions are tested on the projected reads. -/
def coarse (t : ℕ) : CoverGas A (Torus n) C where
  pool := G.pool
  tags := G.tags
  foot i := project z t (G.foot i)
  weight := G.weight
  occupied := G.occupied

private theorem reserve {ε V L p q : ℝ} (hv : 1 ≤ V) (hl : 0 ≤ L)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (he : ε ≤ 1) (h : V * L * (p + 2*q) ≤ ε) :
    L * p + 2 * (L * q) ≤ ε * V⁻¹ ∧ L * q ≤ 1 ∧ V * (V⁻¹ + L*q) ≤ 2 := by
  have hv' : 0 < V := zero_lt_one.trans_le hv
  have h₁ : L * p + 2 * (L * q) ≤ ε * V⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hv']
    linarith
  have h₂ : L*q ≤ V⁻¹ := by
    linarith [mul_nonneg hl hp, mul_nonneg hl hq,
      mul_le_mul_of_nonneg_right he (inv_pos.mpr hv').le]
  refine ⟨h₁, h₂.trans (inv_le_one_of_one_le₀ hv), ?_⟩
  rw [mul_add, mul_inv_cancel₀ hv'.ne']
  have h₃ := mul_le_mul_of_nonneg_left h₂ hv'.le
  rw [mul_inv_cancel₀ hv'.ne'] at h₃
  linarith

private theorem at_sites {X : Type*} [Fintype X] [inst : DecidableEq X]
    (H : CoverGas A X C) (g : R → Finset X) (W : Finset X → ℝ)
    (hw : ∀ S, 1 ≤ W S) (hu : ∀ S T, ¬Disjoint S T → W (S ∪ T) ≤ W S * W T)
    {P : C → ℝ} {ρ : R → ℝ} {ε σ p q : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1) (hs : 0 ≤ σ)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hsmall : p + 2*q ≤ ε * σ)
    (hg : ∀ i ∈ H.pool, (H.foot i).Nonempty) (hf : ∀ i, (g i).Nonempty)
    (hP : ∀ i ∈ H.pool, 0 ≤ P i) (hρ : ∀ i, 0 ≤ ρ i)
    (hprim : ∀ x, ∑ i ∈ H.pool with x ∈ H.foot i,
      W (H.foot i) * P i * Real.exp ((H.foot i).card * σ) ≤ p)
    (hreg : ∀ x, ∑ i : R with x ∈ g i,
      W (g i) * ρ i * Real.exp ((g i).card * (σ + q)) ≤ q) :
    let E := CoverGas.componentBound g H P ρ
    (∀ u : C → ℝ, (∀ i ∈ H.pool, |u i| ≤ P i) →
      ∀ w : R → ℝ, (∀ i, |w i| ≤ ρ i) →
      let D := CoverGas.withRegular g w (H.reweight u)
      (∀ U, |D.dress.weight U| ≤ E U) ∧
      (∀ L, 0 < partitionFunction (plaquetteGraph g) w L) ∧
      ∀ (S : Finset A) (B : Finset X) (F : Finset C → ℝ),
      regularPartition g w B * (∑ Γ ∈ D.dress.covers S B,
        F (CoverGas.original g H (D.primary (Γ.biUnion id))) * ∏ U ∈ Γ, D.dress.weight U) =
      ∑ I ∈ H.covers S B, F I * (∏ i ∈ I, u i) * regularPartition g w (B ∪ I.biUnion H.foot)) ∧
    ∀ T : Finset ↥H.pool,
      let D := CoverGas.withRegular g (fun _ => 0) H
      ∑ U ∈ D.dress.pool with (∃ i ∈ T, Sum.inl i ∈ U) ∧ 1 < U.card,
        W (D.dress.foot U) * E U ≤
      ε * ∑ i ∈ T, W (H.foot i.1) * P i.1 * Real.exp ((H.foot i.1).card * σ) := by
  have h : inst = Classical.typeDecidableEq X := Subsingleton.elim _ _
  subst inst
  have hb := CoverGas.attachment_estimate W g hw hu H P ρ he he' hs hq hq' hsmall
    hf hP hρ hprim hreg
  refine ⟨?_, hb.2.2⟩
  intro u hu' w hw'
  obtain ⟨hpos, hu''⟩ := hb.2.1 u hu' w hw'
  exact ⟨hu'', hpos, CoverGas.sum_with_regular g w (H.reweight u) hf hg hpos⟩

/-- After projection and enlargement the combined gas obeys a
uniform small bound at selected roots. Both the exact change of the
signed sum and its nonlinear estimate use the same component labels. -/
theorem projected_attachments (hr : 0 < r) (hs : 0 < s) (ht : 3*r+t ≤ 2^k*s)
    (ha : 0 ≤ a) (hγ : 2 * (a + 2) * ((2^d)^k : ℕ) ≤ b * γ)
    {ε p q : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hsmall : (((2*s+1)^d : ℕ) : ℝ) * conversion d b t k a * (p + 2*q) ≤ ε)
    (hg : ∀ i ∈ G.pool, (G.foot i).Nonempty) (hf : ∀ i, (f i).Nonempty)
    {P : C → ℝ} {ρ : R → ℝ} (hP : ∀ i ∈ G.pool, 0 ≤ P i) (hρ : ∀ i, 0 ≤ ρ i)
    (hprim : ∀ x, ∑ i ∈ G.pool with x ∈ G.foot i, weight r γ (G.foot i) * P i ≤ p)
    (hreg : ∀ x, ∑ i : R with x ∈ f i, weight r γ (f i) * ρ i ≤ q) :
    let H := coarse z G t
    let g := fun i => project z t (f i)
    let E := CoverGas.componentBound g H P ρ
    (∀ u : C → ℝ, (∀ i ∈ G.pool, |u i| ≤ P i) →
      ∀ w : R → ℝ, (∀ i, |w i| ≤ ρ i) →
      let D := CoverGas.withRegular g w (H.reweight u)
      (∀ U, |D.dress.weight U| ≤ E U) ∧
      (∀ L, 0 < partitionFunction (plaquetteGraph g) w L) ∧
      ∀ (S : Finset A) (B : Finset (Torus n)) (F : Finset C → ℝ),
      regularPartition g w B * (∑ Γ ∈ D.dress.covers S B,
        F (CoverGas.original g H (D.primary (Γ.biUnion id))) * ∏ U ∈ Γ, D.dress.weight U) =
      ∑ I ∈ H.covers S B, F I * (∏ i ∈ I, u i) * regularPartition g w (B ∪ I.biUnion H.foot)) ∧
    ∀ T : Finset ↥H.pool,
      let D := CoverGas.withRegular g (fun _ => 0) H
      ∑ U ∈ D.dress.pool with (∃ i ∈ T, Sum.inl i ∈ U) ∧ 1 < U.card,
        weight s a (D.dress.foot U) * E U ≤
      ε * overhead d k a * ∑ i ∈ T, weight r γ (G.foot i.1) * P i.1 := by
  let V := (((2*s+1)^d : ℕ) : ℝ)
  let L := conversion d b t k a
  have hv : 1 ≤ V := by unfold V; exact_mod_cast Nat.one_le_pow d (2*s+1) (by omega)
  have hv' := zero_lt_one.trans_le hv
  have hl : 0 ≤ L := by unfold L conversion overhead; positivity
  obtain ⟨h₁,h₂,h₃⟩ := reserve hv hl hp hq he' hsmall
  have hs' : V * V⁻¹ ≤ 2 := by rw [mul_inv_cancel₀ hv'.ne']; norm_num
  have hy : 0 ≤ V⁻¹ := (inv_pos.mpr hv').le
  let g := fun i => project z t (f i)
  let H := coarse z G t
  have hn : ∀ i, (g i).Nonempty := fun i => project_nonempty z (hf i)
  have hu : ∀ S T : Finset (Torus n), ¬Disjoint S T →
      weight s a (S ∪ T) ≤ weight s a S * weight s a T :=
    (covers hs).exp_weight ha
  have hw (S : Finset (Torus n)) : 1 ≤ weight s a S :=
    Real.one_le_exp (mul_nonneg ha (Nat.cast_nonneg _))
  have hb := at_sites H g (weight s a) hw hu he he' hy (mul_nonneg hl hq) h₂ h₁
    (fun i hi => project_nonempty z (hg i hi)) hn hP hρ
    (project_hit z G.pool G.foot hr hs ht ha hγ hy hs' hP hp hprim)
    (project_hit z univ f hr hs ht ha hγ (add_nonneg hy (mul_nonneg hl hq)) h₃
      (fun i _ => hρ i) hq hreg)
  refine ⟨hb.1, ?_⟩
  intro T
  dsimp only
  refine (hb.2 T).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ he
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  exact project_price z hr hs ht ha hγ hy hs' (G.foot i.1) (hP i.1 i.2)

end Mettapedia.Combinatorics.PolymerGas.CoverBox
