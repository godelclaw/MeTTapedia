import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLinearization

/-!
# Fourth powers under the linearized ordered path average

The counting fourth norm is critical in four dimensions. Translated
two-link sums have norm at most one. Repeated endpoint corrections
cost at most linearly in the number of steps because each old gradient
is sampled on the anchors.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Finset
open scoped Classical ENNReal

namespace Mettapedia.QuantumTheory.YangMills.MaxwellAveragedFourth

open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open MaxwellAveragedBlock SU2WilsonAveragedLinearization SU2WilsonAveragedPaths

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

def fourth (f : ι → ℝ) : ℝ := ‖WithLp.toLp 4 f‖

lemma fourth_nonneg (f : ι → ℝ) : 0 ≤ fourth f := norm_nonneg _

lemma fourth_add (f g : ι → ℝ) : fourth (f + g) ≤ fourth f + fourth g :=
  norm_add_le (WithLp.toLp 4 f) (WithLp.toLp 4 g)

lemma fourth_pow (f : ι → ℝ) : fourth f ^ 4 = ∑ i, f i ^ 4 := by
  rw [fourth,PiLp.norm_eq_sum (by norm_num : 0 < (4 : ℝ≥0∞).toReal)]
  norm_num [Real.norm_eq_abs, show Even 4 by decide]
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num [Even.pow_abs (by decide : Even 4)]

lemma fourth_le {f : ι → ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∑ i, f i ^ 4 ≤ M^4) :
    fourth f ≤ M := by
  rw [← fourth_pow] at h
  exact le_of_not_gt fun h' => h.not_gt (pow_lt_pow_left₀ h' hM (by decide))

lemma sample (e : ι → κ) (he : Function.Injective e) (f : κ → ℝ) :
    fourth (fun i => f (e i)) ≤ fourth f := by
  apply fourth_le (fourth_nonneg _)
  rw [fourth_pow]
  apply sum_le_sum_of_injOn e
  · exact he.injOn
  · exact subset_univ _
  · intro i _; exact le_rfl
  · intro i _ _; positivity

omit [Fintype κ] in
private lemma fourth_sum (s : Finset κ) (f : κ → ℝ) :
    (∑ i ∈ s, f i)^4 ≤ (s.card : ℝ)^3 * ∑ i ∈ s, f i^4 := by
  have h := sq_sum_le_card_mul_sum_sq (s := s) (f := f)
  have k := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => f i ^ 2)
  simp only [← pow_mul] at k
  rw [show 4 = 2 * 2 by decide,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans ?_
  rw [mul_pow,show (s.card : ℝ)^3 = s.card ^ 2 * (s.card : ℝ) by ring,mul_assoc]
  exact mul_le_mul_of_nonneg_left k (sq_nonneg _)

/-- The factor 2 from length and the factor 16 from counting cells cancel. -/
theorem translated_fourth (A : Link 4 (doubleIndex n) → ℝ) :
    fourth (block A) ≤ fourth A := by
  have hp (μ : Fin 4) : (∑ x : Site 4 n, block A (x,μ)^4) ≤
      ∑ z : Site 4 (doubleIndex n), A (z,μ)^4 := by
    calc
      _ ≤ ∑ x : Site 4 n, (1/2:ℝ) * ∑ ε : Cell 4,
          (A (cellPoint x ε,μ)^4 + A (cellPoint x ε+step μ,μ)^4) := by
        apply sum_le_sum
        intro x _
        let f : Cell 4 × Fin 2 → ℝ := fun p =>
          if p.2=0 then A (cellPoint x p.1,μ) else A (cellPoint x p.1+step μ,μ)
        have h := fourth_sum univ f
        rw [card_univ, show Fintype.card (Cell 4 × Fin 2) = 32 by norm_num [Cell]] at h
        simp only [Fintype.sum_prod_type,Fin.sum_univ_two,f,ite_true,
          show (1:Fin 2)≠0 by decide,ite_false,Nat.cast_ofNat] at h
        rw [block,mul_pow]
        linarith only [h]
      _ = _ := by
        rw [← mul_sum]
        simp_rw [sum_add_distrib]
        rw [sum_cells (fun z => A (z,μ)^4),sum_cells_shift (fun z => A (z,μ)^4) (step μ)]
        ring
  apply fourth_le (fourth_nonneg _)
  rw [fourth_pow,Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,
    sum_comm (s := univ) (t := (univ : Finset (Fin 4)))]
  exact sum_le_sum fun μ _ => hp μ

lemma walk_fourth (A : Link 4 (doubleIndex n) → ℝ) (ds : List (Fin 4))
    (x : Site 4 n → Site 4 (doubleIndex n)) (hx : Function.Injective x) :
    fourth (fun z => walkSum A (x z) ds) ≤ ds.length * fourth A := by
  induction ds generalizing x with
  | nil => apply fourth_le (mul_nonneg (by positivity) (fourth_nonneg _)); simp [walkSum]
  | cons μ ds ih =>
    let e := fun z => (x z, μ)
    have h : Function.Injective e := fun _ _ he => hx (congrArg Prod.fst he)
    let y := fun z => x z + step μ
    have hy : Function.Injective y := fun _ _ he => hx (add_right_cancel he)
    refine (fourth_add (fun z => A (e z)) (fun z => walkSum A (y z) ds)).trans ?_
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm (_ * fourth A) (fourth A)]
    exact add_le_add (sample e h A) (ih y hy)

def endpoints (A : Link 4 (doubleIndex n) → ℝ) (x : Site 4 n) :=
  -(1/16:ℝ) * ∑ ε : Cell 4, walkSum A (doubleSite x) (directions ε)

lemma endpoints_fourth (A : Link 4 (doubleIndex n) → ℝ) :
    fourth (endpoints A) ≤ 4 * fourth A := by
  have hc : #(univ : Finset (Cell 4)) = 16 := by norm_num [Cell]
  let f (ε : Cell 4) (x : Site 4 n) := walkSum A (doubleSite x) (directions ε)
  have he (ε : Cell 4) : fourth (f ε) ≤ 4 * fourth A := by
    have hl : (directions ε).length ≤ 4 := by
      unfold directions
      split_ifs <;> decide
    refine (walk_fourth A (directions ε) doubleSite doubleSite_injective).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (fourth_nonneg _)
  apply fourth_le (mul_nonneg (by norm_num) (fourth_nonneg _))
  calc
    _ ≤ ∑ x, (1/16:ℝ) * ∑ ε, (f ε x)^4 := by
      apply sum_le_sum
      intro x _
      have ht := fourth_sum univ (fun ε => f ε x)
      rw [hc,Nat.cast_ofNat] at ht
      change ((-(1/16:ℝ)) * ∑ ε, f ε x)^4 ≤ _
      rw [mul_pow]
      linarith only [ht]
    _ ≤ _ := by
      rw [← mul_sum,sum_comm]
      have h := sum_le_sum (s := univ) (fun ε _ =>
        pow_le_pow_left₀ (fourth_nonneg _) (he ε) 4)
      simp_rw [fourth_pow] at h
      rw [sum_const,hc,nsmul_eq_mul,Nat.cast_ofNat] at h
      linarith only [h]

lemma gradient_fourth (φ : Site 4 n → ℝ) :
    fourth (gradient φ) ≤ 4 * fourth φ := by
  apply fourth_le (mul_nonneg (by norm_num) (fourth_nonneg _))
  rw [Fintype.sum_prod_type,sum_comm,mul_pow,fourth_pow]
  have h (μ : Fin 4) : (∑ x, gradient φ (x,μ)^4) ≤ 16 * ∑ x, (φ x)^4 := by
    calc
      _ ≤ ∑ x, 8 * ((φ (x+step μ))^4 + (φ x)^4) := by
        apply sum_le_sum
        intro x _
        have hh := fourth_sum univ (![φ (x+step μ), -φ x] : Fin 2 → ℝ)
        norm_num [Fin.sum_univ_two] at hh
        simpa [gradient,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hh
      _ = _ := by
        rw [← mul_sum,sum_add_distrib,
          show (∑ x, (φ (x+step μ))^4) = ∑ x, (φ x)^4 from
            Equiv.sum_comp (Equiv.addRight (step μ)) (fun x => (φ x)^4)]
        ring
  have hh := sum_le_sum (s := univ) fun μ _ => h μ
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  norm_num only [Nat.cast_ofNat] at hh
  linarith only [hh,show 0 ≤ ∑ x, (φ x)^4 by positivity]

lemma ordered_step (A : Link 4 (doubleIndex n) → ℝ) (φ : Site 4 (doubleIndex n) → ℝ) :
    MaxwellAveragedGap.block (A + gradient φ) =
    block A + gradient (endpoints A + fun x => φ (doubleSite x)) := by
  have ha (B : Link 4 (doubleIndex n) → ℝ) :
      MaxwellAveragedGap.block (A + B) =
      MaxwellAveragedGap.block A + MaxwellAveragedGap.block B := by
    have h : MaxwellAveragedGap.rooted (A+B) =
        MaxwellAveragedGap.rooted A + MaxwellAveragedGap.rooted B := by
      have hh : gaugePotential (A+B) = gaugePotential A + gaugePotential B := by
        funext x
        simp only [gaugePotential,Pi.add_apply,← sum_add_distrib]
        exact sum_congr rfl fun i _ => by split <;> simp
      rw [MaxwellAveragedGap.rooted,hh,MaxwellAveragedAnchors.gradient_add]
      unfold MaxwellAveragedGap.rooted
      abel
    rw [MaxwellAveragedGap.block,h,MaxwellAveragedAnchors.block_add]
    rfl
  rw [ha,SU2WilsonAveragedLinearization.block_gradient,MaxwellAveragedAnchors.gradient_add,
    ← add_assoc]
  congr 1
  funext l
  rw [block_eq_average_pathSum]
  simp only [pathSum,block,Pi.add_apply,gradient,endpoints,sum_add_distrib,sum_sub_distrib]
  ring

def ordered (n : ℕ) :
    (j : ℕ) → (Link 4 (scaleIndex n j) → ℝ) → Link 4 n → ℝ
  | 0,A => A
  | j+1,A => ordered n j (MaxwellAveragedGap.block A)

/-- A single potential carries every earlier connector, including an
arbitrary initial gradient. Only the new connector has to be estimated. -/
theorem ordered_decomposition (n : ℕ) :
    ∀ j (A : Link 4 (scaleIndex n j) → ℝ) (φ : Site 4 (scaleIndex n j) → ℝ),
    ∃ ψ : Site 4 n → ℝ, ordered n j (A + gradient φ) = iterate n j A + gradient ψ ∧
      fourth ψ ≤ fourth φ + 4 * j * fourth A := by
  intro j
  induction j with
  | zero => intro A φ; exact ⟨φ,rfl,by simp; exact le_rfl⟩
  | succ j ih =>
    intro A φ
    dsimp only [scaleIndex] at A φ
    erw [ordered,ordered_step A φ,iterate]
    obtain ⟨ψ,hψ,h⟩ := ih (block A) (endpoints A + fun x => φ (doubleSite x))
    refine ⟨ψ,hψ,h.trans ?_⟩
    have h₁ := (fourth_add (endpoints A) (fun x => φ (doubleSite x))).trans
      (add_le_add (endpoints_fourth A) (sample doubleSite doubleSite_injective φ))
    push_cast
    linarith! only [h₁,mul_le_mul_of_nonneg_left (translated_fourth A)
      (by positivity : 0 ≤ 4 * (j:ℝ))]

theorem ordered_fourth (n j : ℕ) (A : Link 4 (scaleIndex n j) → ℝ) :
    fourth (ordered n j A) ≤ (1 + 16 * (j:ℝ)) * fourth A := by
  have ht : ∀ k (B : Link 4 (scaleIndex n k) → ℝ), fourth (iterate n k B) ≤ fourth B := by
    intro k
    induction k with
    | zero => intro B; exact le_rfl
    | succ k ih => intro B; exact (ih (block B)).trans (translated_fourth B)
  obtain ⟨ψ,hψ,h⟩ := ordered_decomposition n j A 0
  rw [show gradient (0 : Site 4 (scaleIndex n j) → ℝ) = 0 by ext; simp [gradient], add_zero] at hψ
  rw [show fourth (0 : Site 4 (scaleIndex n j) → ℝ) = 0 by simp [fourth]] at h
  rw [hψ]
  exact (fourth_add _ _).trans (by linarith only [ht j A,gradient_fourth ψ,h])

end Mettapedia.QuantumTheory.YangMills.MaxwellAveragedFourth
