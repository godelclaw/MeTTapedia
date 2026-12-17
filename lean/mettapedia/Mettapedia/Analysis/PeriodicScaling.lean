import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Uniqueness from two periodic descriptions at large scales

Suppose a quantity admits a limiting profile periodic in log scale for
each of two blocking factors. When the ratio of periods is irrational,
the original quantity has an ordinary limit. The two coarse procedures
need only approximate the same quantity at infinity.
-/

set_option autoImplicit false

open Filter Function Real Topology

namespace Mettapedia.Analysis.PeriodicScaling

/-- Distinct primes have incommensurable logarithms. -/
theorem prime_logs {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Irrational (log p / log q) := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hlt := div_pos (log_pos hp') (log_pos hq')
  rintro ⟨r, hr⟩
  have hr' : 0 < (r : ℝ) := hr.symm ▸ hlt
  have hrp : 0 < r := by exact_mod_cast hr'
  have hn := Rat.num_pos.mpr hrp
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  rw [Rat.cast_def, ← Int.toNat_of_nonneg hn.le, Int.cast_natCast] at hr
  have he := (div_eq_div_iff hd.ne' (log_pos hq').ne').mp hr
  have ht : log ((p : ℝ) ^ r.den) = log ((q : ℝ) ^ r.num.toNat) := by
    rw [log_pow, log_pow, mul_comm (r.den : ℝ), he]
  have hx : (p : ℝ) ^ r.den = (q : ℝ) ^ r.num.toNat :=
    log_injOn_pos (by rw [Set.mem_Ioi]; positivity) (by rw [Set.mem_Ioi]; positivity) ht
  have h : p ^ r.den = q ^ r.num.toNat := by exact_mod_cast hx
  have hdiv : p ∣ q ^ r.num.toNat := h ▸ dvd_pow_self p r.den_pos.ne'
  exact hne ((hq.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hdiv)).symm

/-- Grouping any positive numbers of steps does not introduce a common
period. The one-loop scale factor D is the same in both descriptions. -/
theorem grouped_logs {p q m n : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hm : m ≠ 0) (hn : n ≠ 0) {D : ℝ} (hd : D ≠ 0) :
    Irrational (D * log ((p : ℝ)^m) / (D * log ((q : ℝ)^n))) := by
  rw [mul_div_mul_left _ _ hd, log_pow, log_pow]
  convert ((prime_logs hp hq hne).natCast_mul hm).div_natCast hn using 1
  rw [div_mul_eq_div_div_swap, mul_div_assoc]

section Period

variable {A : Type*} [TopologicalSpace A] [T2Space A] {a b : ℝ} {f : ℝ → A}

/-- Two periods force a continuous function to be constant. -/
theorem constant (hf : Continuous f) (ha : Periodic f a) (hb : Periodic f b)
    (hi : Irrational (a / b)) (x : ℝ) : f x = f 0 := by
  have hd := dense_addSubgroupClosure_pair_iff.mpr hi
  have h : (AddSubgroup.closure {a,b} : Set ℝ) ⊆ {y | f y = f 0} := by
    intro y hy
    have hu : Periodic f y := by
      refine AddSubgroup.closure_induction (p := fun y _ => Periodic f y)
        ?_ ?_ (fun _ _ _ _ u v => u.add_period v) (fun _ _ u => u.neg) hy
      · intro w hw
        rcases Set.mem_insert_iff.mp hw with rfl | hw
        · exact ha
        · exact (Set.mem_singleton_iff.mp hw).symm ▸ hb
      · exact fun y => by rw [add_zero]
    simpa using hu 0
  have h' := closure_minimal h (isClosed_eq hf continuous_const)
  rw [hd.closure_eq] at h'
  exact h' (Set.mem_univ x)

/-- A limit determines a periodic function everywhere. -/
theorem of_limit (ha : 0 < a) (hf : Periodic f a) {v : A} (ht : Tendsto f atTop (𝓝 v))
    (x : ℝ) : f x = v := by
  have hs : Tendsto (fun n : ℕ => x + n * a) atTop atTop :=
    tendsto_atTop_add_const_left _ x (tendsto_natCast_atTop_atTop.atTop_mul_const ha)
  exact tendsto_nhds_unique tendsto_const_nhds
    ((ht.comp hs).congr' (Eventually.of_forall fun n => hf.nat_mul n x))

end Period

variable {A : Type*} [TopologicalSpace A] [T2Space A] [AddCommGroup A]
    [IsTopologicalAddGroup A] {a b : ℝ} {f g h : ℝ → A}

/-- Only the first limiting profile needs a continuity assumption. -/
theorem common_limit (ha : 0 < a) (hi : Irrational (a / b)) (hf : Continuous f)
    (hf' : Periodic f a) (hg : Periodic g b)
    (h₁ : Tendsto (fun x => h x - f x) atTop (𝓝 0))
    (h₂ : Tendsto (fun x => h x - g x) atTop (𝓝 0)) :
    Tendsto h atTop (𝓝 (f 0)) := by
  have hfg : Tendsto (fun x => f x - g x) atTop (𝓝 0) := by
    simpa using h₂.sub h₁
  have hp : Periodic f b := by
    have hshift := hfg.comp (tendsto_atTop_add_const_right atTop b tendsto_id)
    have ht : Tendsto (fun x => f (x+b) - f x) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, hg _, sub_sub_sub_cancel_right, sub_zero]
        using hshift.sub hfg
    have hu : Periodic (fun x => f (x+b) - f x) a := by
      intro x
      dsimp only
      rw [add_right_comm, hf' _, hf' _]
    exact fun x => sub_eq_zero.mp (of_limit ha hu ht x)
  simpa only [constant hf hf' hp hi, sub_add_cancel, zero_add] using h₁.add_const (f 0)

end Mettapedia.Analysis.PeriodicScaling
