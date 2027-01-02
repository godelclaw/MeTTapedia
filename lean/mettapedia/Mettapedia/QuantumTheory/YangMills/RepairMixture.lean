import Mettapedia.QuantumTheory.YangMills.RepairAssembly

/-!
# The normalized mixture over all priorities and signed local frames

The order and the frame at every site are independent uniform choices.
The activation probabilities depend on the input. All choices for one
field are made before multiplying the retained link factors.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge

open CenteredConnectors CenteredWords SU2CenteredBlock LocalAxes
open SU2WilsonBlockPilot (SU2)
open V14HypercubicFDCensus (Hypercubic4)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)

namespace Test

variable {n n' : Axis → ℕ} {h : Hypercubic4} {J : Box n ≃ Box n'}

/-- The raw field enters both thresholds. -/
theorem chance_pull (T : Test) (hj : Respects h (unit n) (unit n') J)
    (U : Field (Box n') SU2) (x : Box n) :
    T.chance (pull h (unit n') J U) x = T.chance U (J x) := by
  rw [chance,chance,peak_pull hj]
  congr 1
  refine prod_equiv J ?_ fun a _ => by rw [peak_pull hj]
  intro a
  simp only [shell,mem_sdiff,box_map hj]

variable [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)]

theorem chosen_pull (T : Test) (hj : Respects h (unit n) (unit n') J)
    {r : Box n ↪ ℕ} {r' : Box n' ↪ ℕ} (hr : ∀ a, r' (J a) = r a)
    {A : Box n → Bool} {A' : Box n' → Bool} (ha : ∀ a, A' (J a) = A a)
    (a : Box n) : J a ∈ T.chosen r' A' ↔ a ∈ T.chosen r A := by
  rw [mem_chosen,mem_chosen,ha,hr]
  refine and_congr_right fun _ => ⟨fun h₁ y hy hy' => ?_,fun h₁ y hy hy' => ?_⟩
  · rw [← hr y]
    exact h₁ _ ((box_map hj).mpr hy) (by rwa [ha])
  · obtain ⟨y,rfl⟩ := J.surjective y
    rw [hr]
    exact h₁ _ ((box_map hj).mp hy) (by rwa [← ha])

theorem prob_pull (T : Test) (hj : Respects h (unit n) (unit n') J)
    (U : Field (Box n') SU2)
    {A : Box n → Bool} {A' : Box n' → Bool} (ha : ∀ a, A' (J a) = A a) :
    T.prob (pull h (unit n') J U) A = T.prob U A' := by
  refine prod_equiv J (fun _ => by simp) fun a _ => ?_
  rw [chance_pull T hj,ha]

abbrev Draw (n : Axis → ℕ) [∀ i, NeZero (n i)] :=
  (Box n ≃ Fin (Fintype.card (Box n))) × (Box n → Hypercubic4)

instance draw_nonempty : Nonempty (Draw n) :=
  ⟨Fintype.equivFin _,fun _ => Hypercubic4.one⟩

def priority (u : Draw n) : Box n ↪ ℕ :=
  (u.1.toEmbedding).trans Fin.valEmbedding

private def axes (h : Hypercubic4) : Hypercubic4 ≃ Hypercubic4 where
  toFun := h.compose
  invFun := h.inverse.compose
  left_inv p := by simp [Hypercubic4.compose_assoc]
  right_inv p := by simp [Hypercubic4.compose_assoc]

def carry (h : Hypercubic4) (J : Box n ≃ Box n') : Draw n ≃ Draw n' :=
  Equiv.prodCongr (Equiv.equivCongr J (finCongr (Fintype.card_congr J)))
    (Equiv.arrowCongr J (axes h))

theorem priority_carry (h : Hypercubic4) (J : Box n ≃ Box n') (u : Draw n) (a : Box n) :
    priority (carry h J u) (J a) = priority u a := by
  change (finCongr (Fintype.card_congr J) (u.1 (J.symm (J a)))).val = (u.1 a).val
  simp

theorem axes_carry (h : Hypercubic4) (J : Box n ≃ Box n') (u : Draw n) (a : Box n) :
    (carry h J u).2 (J a) = h.compose (u.2 a) := by
  change h.compose (u.2 (J.symm (J a))) = _
  rw [Equiv.symm_apply_apply]

variable {X X' : Type} [AddCommGroup X] [Fintype X] [AddCommGroup X'] [Fintype X']
  (T : Test) (m R : ℕ) (B : Block X (Box n)) (s : ℝ)

/-- The marked input is left untouched. Only the argument of the
centered density inside each summand is replaced. -/
def branch (u : Draw n) : C(Field X SU2 × Field (Box n) SU2, ℝ) :=
  ⟨fun p => ∑ A, T.prob p.2 A *
    B.density s (p.1,assemble m R (T.chosen (priority u) A) u.2 p.2), by
    apply continuous_finsetSum
    intro A _
    exact ((T.prob_continuous A).comp continuous_snd).mul
      ((B.density s).continuous.comp
        (continuous_fst.prodMk ((assemble_continuous m R _ _).comp continuous_snd)))⟩

theorem branch_pos (u : Draw n) (p : Field X SU2 × Field (Box n) SU2) :
    0 < T.branch m R B s u p := by
  obtain ⟨A,ha,hA⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ A, T.prob p.2 A) ≠ 0 from
    (T.total p.2).trans_ne one_ne_zero)
  exact sum_pos' (fun a _ => mul_nonneg (T.prob_nonneg p.2 a) (B.density_pos s _).le)
    ⟨A,ha,mul_pos (lt_of_le_of_ne (T.prob_nonneg p.2 A) (Ne.symm hA)) (B.density_pos s _)⟩

theorem branch_one (u : Draw n) (U : Field (Box n) SU2) :
    (∫ V, T.branch m R B s u (V,U)) = 1 := by
  change (∫ V, ∑ A, T.prob U A *
    B.density s (V,assemble m R (T.chosen (priority u) A) u.2 U)) = 1
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul,B.normalized,mul_one]
    exact T.total U
  · intro A _
    exact CompactTransferGap.IntegralKernel.integrable_continuous_fun _
      (continuous_const.mul ((B.density s).continuous.comp (continuous_id.prodMk continuous_const)))

theorem branch_gauge (hm : R < m) (hf : B.fine = unit n) (u : Draw n) (g : Box n → SU2)
    (U : Field (Box n) SU2) (V : Field X SU2) :
    T.branch m R B s u (CenteredWords.gauge B.coarse (g ∘ B.anchor) V,
      CenteredWords.gauge (unit n) g U) = T.branch m R B s u (V,U) := by
  refine sum_congr rfl fun A _ => ?_
  dsimp only
  rw [prob_gauge,assemble_gauge hm,← hf,B.density_gauge]

theorem branch_regular (u : Draw n) {U : Field (Box n) SU2}
    (hU : ∀ x, peak U x ≤ T.θ/2) (V : Field X SU2) :
    T.branch m R B s u (V,U) = B.density s (V,U) := by
  calc
    _ = ∑ A, T.prob U A * B.density s (V,U) := by
      refine sum_congr rfl fun A _ => ?_
      dsimp only
      by_cases hp : T.prob U A = 0
      · rw [hp,zero_mul,zero_mul]
      have he : T.chosen (priority u) A = ∅ := by
        apply eq_empty_of_forall_notMem
        exact fun x hx => (not_lt.mpr (hU x)) (checked hp (mem_chosen.mp hx).1).1
      rw [he,assemble_empty]
    _ = _ := by rw [← sum_mul,T.total,one_mul]

theorem branch_pull (hw : 2*m ≤ T.outer) (B' : Block X' (Box n'))
    (hf : B.fine = unit n) (hf' : B'.fine = unit n') (hk : B.k = B'.k)
    (I : X ≃ X') (hj : Respects h (unit n) (unit n') J)
    (ha : ∀ x, J (B.anchor x) = B'.anchor (I x))
    (u : Draw n) (U : Field (Box n') SU2) (V : Field X' SU2) :
    T.branch m R B s u (pull h B'.coarse I V,pull h (unit n') J U) =
      T.branch m R B' s (carry h J u) (V,U) := by
  let e := Equiv.arrowCongr J (Equiv.refl Bool)
  refine sum_equiv e (fun _ => by simp) fun A _ => ?_
  have he (a : Box n) : e A (J a) = A a := by
    change A (J.symm (J a)) = _
    rw [Equiv.symm_apply_apply]
  dsimp only
  rw [prob_pull T hj U he]
  by_cases hp : T.prob U (e A) = 0
  · rw [hp,zero_mul,zero_mul]
  have hc := T.chosen_pull hj (priority_carry h J u) he
  rw [assemble_pull hj hc (axes_carry h J u) (cubes hp hw)]
  have hs : Respects h B.fine B'.fine J := by rwa [hf,hf']
  rw [← hf',B.density_pull B' hk s h I J hs ha]

def mixture : C(Field X SU2 × Field (Box n) SU2, ℝ) :=
  ⟨fun p => (Fintype.card (Draw n) : ℝ)⁻¹ * ∑ u, T.branch m R B s u p,
    continuous_const.mul (continuous_finsetSum _ fun u _ => (T.branch m R B s u).continuous)⟩

private lemma mixture_apply (p : Field X SU2 × Field (Box n) SU2) :
    T.mixture m R B s p = (Fintype.card (Draw n) : ℝ)⁻¹ * ∑ u, T.branch m R B s u p := rfl

theorem mixture_pos (p : Field X SU2 × Field (Box n) SU2) : 0 < T.mixture m R B s p :=
  mul_pos (inv_pos.mpr (by exact_mod_cast Fintype.card_pos))
    (sum_pos (fun u _ => T.branch_pos m R B s u p) univ_nonempty)

theorem mixture_one (U : Field (Box n) SU2) :
    (∫ V, T.mixture m R B s (V,U)) = 1 := by
  change (∫ V, (Fintype.card (Draw n) : ℝ)⁻¹ * ∑ u, T.branch m R B s u (V,U)) = 1
  rw [integral_const_mul,integral_finsetSum]
  · have hc : (Fintype.card (Draw n) : ℝ) ≠ 0 := by positivity
    simp only [branch_one,sum_const,card_univ,nsmul_eq_mul,mul_one,inv_mul_cancel₀ hc]
  · intro u _
    exact CompactTransferGap.IntegralKernel.integrable_continuous_fun _
      ((T.branch m R B s u).continuous.comp (continuous_id.prodMk continuous_const))

def mixedKernel :
    WilsonKernelTransport.Kernel (X := Field (Box n) SU2) (volume : Measure (Field X SU2)) where
  density := T.mixture m R B s
  positive := T.mixture_pos m R B s
  normalized := T.mixture_one m R B s

theorem mixture_regular {U : Field (Box n) SU2} (hU : ∀ x, peak U x ≤ T.θ/2) (V : Field X SU2) :
    T.mixture m R B s (V,U) = B.density s (V,U) := by
  have hc : (Fintype.card (Draw n) : ℝ) ≠ 0 := by positivity
  simp only [mixture_apply,branch_regular T m R B s _ hU,sum_const,card_univ,
    nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hc,one_mul]

theorem mixture_gauge (hm : R < m) (hf : B.fine = unit n) (g : Box n → SU2)
    (U : Field (Box n) SU2) (V : Field X SU2) :
    T.mixture m R B s (CenteredWords.gauge B.coarse (g ∘ B.anchor) V,
      CenteredWords.gauge (unit n) g U) = T.mixture m R B s (V,U) := by
  simp only [mixture_apply,branch_gauge T m R B s hm hf]

theorem mixture_pull (hw : 2*m ≤ T.outer) (B' : Block X' (Box n'))
    (hf : B.fine = unit n) (hf' : B'.fine = unit n') (hk : B.k = B'.k)
    (I : X ≃ X') (hj : Respects h (unit n) (unit n') J)
    (ha : ∀ x, J (B.anchor x) = B'.anchor (I x))
    (U : Field (Box n') SU2) (V : Field X' SU2) :
    T.mixture m R B s (pull h B'.coarse I V,pull h (unit n') J U) =
      T.mixture m R B' s (V,U) := by
  simp only [mixture_apply,Fintype.card_congr (carry h J)]
  congr 1
  exact sum_equiv (carry h J) (fun _ => by simp)
    (fun u _ => T.branch_pull m R B s hw B' hf hf' hk I hj ha u U V)

end Test

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge
