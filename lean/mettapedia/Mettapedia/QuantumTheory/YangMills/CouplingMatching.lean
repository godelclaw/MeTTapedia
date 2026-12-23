import Mettapedia.QuantumTheory.YangMills.CouplingScale

/-!
# Matching the logarithmic correction from a pressure ratio

Two calibrations of inverse coupling are tested on one scalar observable.
A nonzero first interaction coefficient and bounded second and third
coefficients force both secular shifts to vanish. The estimates are
finite-size inequalities. The expansions in the two calibrations may have
arbitrary size-dependent errors, vanishing only in the weak limit at each
fixed size. No inverse function or convergence of a formal series is used.
-/

set_option autoImplicit false
noncomputable section

open Filter Topology Real

namespace Mettapedia.QuantumTheory.YangMills.CouplingDrift.Matching

/-- Subtract one term and express the residual in the given inverse coupling. -/
def residual (B f : ℝ → ℝ) (a : ℝ) (x : ℝ) : ℝ := B x * (f x - a)

/-- Coefficients through order three in the reciprocal of B. -/
def Expansion (B f : ℝ → ℝ) (a b c d : ℝ) : Prop :=
  Tendsto (residual B (residual B (residual B f a) b) c) atTop (𝓝 d)

/-- Change of inverse coupling by u + v/x + o(1/x). -/
def Shift (B : ℝ → ℝ) (u v : ℝ) : Prop :=
  Tendsto (residual id (B - id) u) atTop (𝓝 v)

variable {A B f : ℝ → ℝ} {a b c d u v s t : ℝ}

theorem previous (hB : Tendsto B atTop atTop)
    (h : Tendsto (residual B f a) atTop (𝓝 b)) : Tendsto f atTop (𝓝 a) := by
  have hh := (hB.inv_tendsto_atTop.mul h).add_const a
  rw [zero_mul, zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [hB.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
  simp only [Pi.inv_apply, residual]
  rw [inv_mul_cancel_left₀ (ne_of_gt hx), sub_add_cancel]

theorem Shift.offset (h : Shift B u v) : Tendsto (B - id) atTop (𝓝 u) :=
  previous tendsto_id h

theorem Shift.large (h : Shift B u v) : Tendsto B atTop atTop := by
  apply (h.offset.add_atTop tendsto_id).congr'
  exact Eventually.of_forall fun x => sub_add_cancel _ _

/-- Each new shift may be measured in the current units. -/
theorem Shift.add (h : Shift B u v)
    (hs : Tendsto (residual B (A - B) s) atTop (𝓝 t)) :
    Shift A (u+s) (v+t) := by
  have h₀ := previous h.large hs
  have hz := h.offset.mul (h₀.sub_const s)
  rw [sub_self, mul_zero] at hz
  have hh := (Tendsto.add h hs).sub hz
  rw [sub_zero] at hh
  refine hh.congr' (Eventually.of_forall fun x => ?_)
  simp only [residual, Pi.sub_apply, id_eq]
  ring

theorem Expansion.unique {a' b' c' d' : ℝ} (hB : Tendsto B atTop atTop)
    (h : Expansion B f a b c d) (h' : Expansion B f a' b' c' d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have hc := previous hB h
  have hc' := previous hB h'
  have hb := previous hB hc
  have hb' := previous hB hc'
  obtain rfl := tendsto_nhds_unique (previous hB hb) (previous hB hb')
  obtain rfl := tendsto_nhds_unique hb hb'
  obtain rfl := tendsto_nhds_unique hc hc'
  exact ⟨rfl, rfl, rfl, tendsto_nhds_unique h h'⟩

/-- Reexpand the same observable. The cubic coefficient is the first
one that detects the reciprocal shift v. -/
theorem Expansion.change (h : Expansion B f a b c d) (hs : Shift B u v) :
    Expansion id f a b (c-u*b) (d-2*u*c+(u^2-v)*b) := by
  have hc := previous hs.large h
  have hb := previous hs.large hc
  have ha := previous hs.large hb
  have hu := hs.offset
  have h₁ : Tendsto (residual id f a) atTop (𝓝 b) := by
    have hh := hb.sub (hu.mul (ha.sub_const a))
    rw [sub_self, mul_zero, sub_zero] at hh
    refine hh.congr' (Eventually.of_forall fun x => ?_)
    simp only [residual, Pi.sub_apply, id_eq]
    ring
  have h₂ : Tendsto (residual id (residual B f a) b) atTop (𝓝 c) := by
    have hh := hc.sub (hu.mul (hb.sub_const b))
    rw [sub_self, mul_zero, sub_zero] at hh
    refine hh.congr' (Eventually.of_forall fun x => ?_)
    simp only [residual, Pi.sub_apply, id_eq]
    ring
  have h₃ : Tendsto (residual id (residual id f a) b) atTop (𝓝 (c-u*b)) := by
    refine (h₂.sub (hu.mul h₁)).congr' (Eventually.of_forall fun x => ?_)
    simp only [residual, Pi.sub_apply, id_eq]
    ring
  have hh := ((((Tendsto.sub h (hu.mul (hc.sub_const c))).sub (hu.mul h₂)).sub
    (hu.mul h₃)).sub (Tendsto.mul_const b hs))
  rw [show d-u*(c-c)-u*c-u*(c-u*b)-v*b = d-2*u*c+(u^2-v)*b by ring] at hh
  refine hh.congr' (Eventually.of_forall fun x => ?_)
  simp only [residual, Pi.sub_apply, id_eq]
  ring

open Finset

/-- Compose a finite sequence of measurements. No uniformity of the
weak-coupling expansions in the length of the sequence is needed. -/
theorem Shift.accumulate {X : ℕ → ℝ → ℝ} {w z : ℕ → ℝ} {n : ℕ}
    (h : Shift (X 0) u v)
    (hs : ∀ i < n, Tendsto (residual (X i) (X (i+1) - X i) (w i)) atTop (𝓝 (z i))) :
    Shift (X n) (u + ∑ i ∈ range n, w i) (v + ∑ i ∈ range n, z i) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ← add_assoc, ← add_assoc]
    exact (ih (fun i hi => hs i (by omega))).add (hs n (by omega))

variable {a' b' c' d' H ε : ℝ}

/-- The two shifts can be recovered exactly by comparing coefficients. -/
theorem identify (hs : Shift B u v) (h : Expansion B f a b c d)
    (h' : Expansion id f a' b' c' d') :
    a = a' ∧ b = b' ∧ u*b = c-c' ∧ v*b = (d-d')-u*(c+c') := by
  obtain ⟨rfl, rfl, hc, hd⟩ := (h.change hs).unique tendsto_id h'
  rw [← hc, ← hd]
  exact ⟨rfl, rfl, by ring, by ring⟩

/-- Finite-size bound. Only a lower bound is needed on the absolute
first coefficient. The constant term can be arbitrarily large. -/
theorem bound (hs : Shift B u v) (h : Expansion B f a b c d)
    (h' : Expansion id f a' b' c' d')
    (he : 0 < ε) (hb : ε ≤ |b|) (hc : |c| ≤ H) (hc' : |c'| ≤ H)
    (hd : |d| ≤ H) (hd' : |d'| ≤ H) :
    |u| ≤ 2*H/ε ∧ |v| ≤ (2*H + (2*H/ε)*(2*H))/ε := by
  obtain ⟨_, _, h₁, h₂⟩ := identify hs h h'
  have hu : |u| ≤ 2*H/ε := by
    rw [le_div_iff₀ he]
    calc
      _ ≤ |u| * |b| := by gcongr
      _ = |c-c'| := by rw [← abs_mul, h₁]
      _ ≤ _ := by linarith [abs_sub c c']
  refine ⟨hu, (le_div_iff₀ he).mpr ?_⟩
  calc
    _ ≤ |v| * |b| := by gcongr
    _ = |(d-d')-u*(c+c')| := by rw [← abs_mul, h₂]
    _ ≤ |d-d'| + |u*(c+c')| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul]
      have hH := (abs_nonneg _).trans hc
      have hh : |c+c'| ≤ 2*H := by linarith [abs_add_le c c']
      exact add_le_add (by linarith [abs_sub d d']) (mul_le_mul hu hh (abs_nonneg _) (by positivity))

/-- If the comparison holds for arbitrarily large depths, the coefficient
of a linear mismatch must vanish. The finite shifts need not converge. -/
theorem match_rate {k C F : ℝ} (h : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∃ v : ℝ, |v| ≤ C ∧ |v - n*k| ≤ F) : k = 0 := by
  by_contra hk
  obtain ⟨N, hN⟩ := exists_nat_gt ((C+F)/|k|)
  obtain ⟨n, hn, t, ht, he⟩ := h N
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hlt := (div_lt_iff₀ (abs_pos.mpr hk)).mp (lt_of_lt_of_le hN hn')
  rw [← abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), ← abs_mul] at hlt
  have ht' := abs_sub t (t-n*k)
  rw [sub_sub_cancel] at ht'
  linarith

/-- Transfer the second coefficient of the running coupling across
calibrations using a common observable. Each depth may use different
measurements and different first-order shifts at every step. -/
theorem match_second {χ α E q : ℝ} (he : 0 < ε) (hE : 0 ≤ E)
    (hq : 0 ≤ q) (hl : q < 1)
    (h : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        ∃ (X : ℕ → ℝ → ℝ) (w z : ℕ → ℝ) (f : ℝ → ℝ) (u v a b c d a' b' c' d' : ℝ),
        Shift (X 0) u v ∧ |v - n*α| ≤ E ∧
        (∀ i < n, Tendsto (residual (X i) (X (i+1) - X i) (w i)) atTop (𝓝 (z i)) ∧
          |z i - χ| ≤ E*q^i) ∧
        Expansion (X n) f a b c d ∧ Expansion id f a' b' c' d' ∧
        ε ≤ |b| ∧ |c| ≤ H ∧ |c'| ≤ H ∧ |d| ≤ H ∧ |d'| ≤ H) : χ = -α := by
  suffices hh : α + χ = 0 by linarith
  apply match_rate (C := (2*H + (2*H/ε)*(2*H))/ε) (F := E + E/(1-q))
  intro N
  obtain ⟨n, hn, X, w, z, f, u, v, a, b, c, d, a', b', c', d', h₀, hv, hstep,
    h₁, h₂, hb, hc, hc', hd, hd'⟩ := h N
  have hs := h₀.accumulate (w := w) (z := z) (n := n) (fun i hi => (hstep i hi).1)
  have hz : |∑ i ∈ range n, (z i - χ)| ≤ E/(1-q) := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    refine le_trans (sum_le_sum (g := fun i => E*q^i)
      (fun i hi => (hstep i (mem_range.mp hi)).2)) ?_
    rw [← mul_sum, le_div_iff₀ (by linarith), mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (show (∑ i ∈ range n, q^i) * (1-q) ≤ 1 by
      linarith [geom_sum_mul q n, pow_nonneg hq n]) hE) (by simp)
  refine ⟨n, hn, _, (bound hs h₁ h₂ he hb hc hc' hd hd').2, ?_⟩
  rw [show v + ∑ i ∈ range n, z i - ↑n*(α+χ) =
      (v - n*α) + ∑ i ∈ range n, (z i - χ) by
        rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; ring]
  exact (abs_add_le ..).trans (add_le_add hv hz)

/-- For SU(2), use log b for l and the coefficient of log(1/a) in the
second correction to the bare inverse coupling. -/
theorem log_length {χ l : ℝ} (hl : 0 < l)
    (he : χ = -(17*l/(3*π^4))) :
    χ*l/(11*l/(3*π^2))^2 = -51/121 := by
  rw [he]
  have := Real.pi_pos
  field_simp
  ring

end Mettapedia.QuantumTheory.YangMills.CouplingDrift.Matching
