import Mettapedia.ProbabilityTheory.BoundaryPropagation
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Paying for a transition by a decrease of rank

A closed relation on compact states with a uniform bound on the length
of every chain has a measurable integer rank. In a random update the
relation need only hold on the surviving outputs of a good draw. The
probability of an exceptional draw then appears with a power fixed by
the rank bound.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped Classical

namespace Mettapedia.ProbabilityTheory.RankedTransition
open BoundaryPropagation

variable {X : Type*} (R : X → X → Prop)

/-- The path starts at x. There is no restriction on its last point. -/
def canRun : ℕ → X → Prop
  | 0, _ => True
  | n+1, x => ∃ y, R x y ∧ canRun n y

def rank (N : ℕ) (x : X) : ℕ :=
  (Finset.range (N+1)).sup (fun n => if canRun R n x then n else 0)

variable {N : ℕ} {x y : X}

theorem rank_le (N : ℕ) (x : X) : rank R N x ≤ N := by
  apply Finset.sup_le
  intro i hi
  split
  · exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  · exact Nat.zero_le _

theorem rank_run (N : ℕ) (x : X) : canRun R (rank R N x) x := by
  have hn : (Finset.range (N+1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  unfold rank
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup _ hn
    (fun n => if canRun R n x then n else 0)
  rw [hi]
  split
  · assumption
  · exact True.intro

theorem decreases (hN : ∀ a, ¬canRun R N a) (h : R x y) :
    rank R N y + 1 ≤ rank R N x := by
  have hl := rank_le R N y
  have he := rank_run R N y
  have hs : rank R N y ≠ N := fun hh => hN y (hh ▸ he)
  have hc : canRun R (rank R N y + 1) x := ⟨y,h,he⟩
  exact Finset.le_sup_of_le (b := rank R N y + 1)
    (Finset.mem_range.mpr (by omega)) (by simp [hc])

section Closed
variable [TopologicalSpace X] [CompactSpace X]
    (hr : IsClosed {p : X × X | R p.1 p.2})

include hr

theorem closed_run (n : ℕ) : IsClosed {x | canRun R n x} := by
  induction n with
  | zero => simp [canRun]
  | succ n ih =>
    have he : {x | canRun R (n+1) x} =
        Prod.fst '' ({p : X × X | R p.1 p.2} ∩ Prod.snd ⁻¹' {x | canRun R n x}) := by
      ext x
      constructor
      · rintro ⟨y,hxy,hy⟩
        exact ⟨(x,y),⟨hxy,hy⟩,rfl⟩
      · rintro ⟨⟨x,y⟩,⟨hxy,hy⟩,rfl⟩
        exact ⟨y,hxy,hy⟩
    rw [he]
    exact isClosedMap_fst_of_compactSpace _ (hr.inter (ih.preimage continuous_snd))

theorem measurable_rank [MeasurableSpace X] [OpensMeasurableSpace X] (N : ℕ) :
    Measurable (rank R N) := by
  have hm (n : ℕ) : Measurable (fun x => if canRun R n x then n else 0) :=
    Measurable.ite (closed_run R hr n).measurableSet measurable_const measurable_const
  unfold rank
  generalize Finset.range (N+1) = t
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty] using (measurable_const (a := (⊥ : ℕ)))
  | @insert i t hi ih =>
    simp only [Finset.sup_insert]
    exact (hm i).sup ih

end Closed

/-- An outcome with zero charge may leave the relation. The bad set can
depend on the input. The output weight can use a smaller base. -/
theorem weighted_draw [MeasurableSpace X] {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} (P : Draw X X ν) (x : X)
    (hN : ∀ a, ¬canRun R N a) (hm : Measurable (rank R N))
    {A B δ : ℝ} (ha : 0 ≤ A) (hab : A ≤ B) (hb : 1 ≤ B)
    {g : Ω → ℝ} (hg : Measurable g) (hg0 : ∀ u, 0 ≤ g u) (hg1 : ∀ u, g u ≤ B)
    {D : Set Ω} (hd : MeasurableSet D)
    (he : (∫ u in D, P.weight (x,u) ∂ν) ≤ δ)
    (hgood : ∀ u ∉ D, g u ≠ 0 → R x (P.out (x,u))) :
    (∫ u, P.weight (x,u) * (g u * A ^ rank R N (P.out (x,u))) ∂ν) ≤
      B ^ rank R N x + δ * B ^ (N+1) := by
  let w (u : Ω) := P.weight (x,u)
  let f (u : Ω) := w u * (g u * A ^ rank R N (P.out (x,u)))
  have hb0 : 0 ≤ B := by linarith
  have hw (u : Ω) : 0 ≤ w u := P.nonneg _
  have hf (u : Ω) : 0 ≤ f u := mul_nonneg (hw u) (mul_nonneg (hg0 _) (pow_nonneg ha _))
  have hi : Integrable w ν := P.integrable x
  have ht (u : Ω) (m : ℕ) (h : rank R N (P.out (x,u)) + 1 ≤ m) :
      f u ≤ w u * B ^ m := by
    refine mul_le_mul_of_nonneg_left ?_ (hw _)
    refine le_trans (mul_le_mul (hg1 _) (pow_le_pow_left₀ ha hab _) (pow_nonneg ha _) hb0) ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hb h
  have htotal (u : Ω) : f u ≤ w u * B ^ (N+1) :=
    ht u _ (Nat.succ_le_succ (rank_le R N _))
  have hf' : Measurable f := by
    have hu : Measurable (fun u : Ω => (x,u)) := measurable_const.prodMk measurable_id
    exact (P.density.comp hu).mul (hg.mul
      (measurable_const.pow (hm.comp (P.endpoint.comp hu))))
  have hfi : Integrable f ν := (hi.mul_const (B ^ (N+1))).mono'
    hf'.aestronglyMeasurable (ae_of_all _ fun u => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hf u)] using htotal u)
  have hc : ∀ u, f u ≤ w u * B ^ rank R N x +
      D.indicator (fun t => w t * B ^ (N+1)) u := by
    intro u
    by_cases h : u ∈ D
    · rw [Set.indicator_of_mem h]
      exact (htotal u).trans (le_add_of_nonneg_left (mul_nonneg (hw _) (pow_nonneg hb0 _)))
    rw [Set.indicator_of_notMem h,add_zero]
    by_cases hz : g u = 0
    · simp [f,hz, mul_nonneg (hw u) (pow_nonneg hb0 (rank R N x))]
    exact ht u _ (decreases R hN (hgood u h hz))
  refine le_trans (integral_mono hfi ((hi.mul_const _).add ((hi.mul_const _).indicator hd)) hc) ?_
  simp only [Pi.add_apply]
  rw [integral_add (hi.mul_const _) ((hi.mul_const _).indicator hd), integral_indicator hd,
    integral_mul_const, integral_mul_const, show (∫ u, w u ∂ν) = 1 from P.one x, one_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right he (pow_nonneg hb0 _)) _

end Mettapedia.ProbabilityTheory.RankedTransition
