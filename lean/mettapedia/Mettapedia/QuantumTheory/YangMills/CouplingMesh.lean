import Mettapedia.QuantumTheory.YangMills.CouplingSignal
import Mettapedia.QuantumTheory.YangMills.WilsonBoxStretch

/-!
# Comparing physical scales for two unrelated block sizes

The common signal is a difference of two Wilson log partition functions
on even cubes. At the smaller terminal side, use the first side on
the other mesh at least as large. The one-sided stretch estimate then
suffices. The two integers need not have any common prime factors.
-/

set_option autoImplicit false
noncomputable section

open Real

namespace Mettapedia.QuantumTheory.YangMills.CouplingDrift.Signal

open SU2RectangularTrace.EvenBox (cube signal signal_le)

variable {m b r i j : ℕ} {V K E D c c' β x y v w H H' : ℝ}

/-- The two log integrals come from the original Wilson measure at
coupling β. The elementary period at depth zero is 2m. -/
def Mesh (m b : ℕ) (V K E D c : ℝ) : Prop :=
  Test (fun β j => cube β (m*b^j)) (fun β j => cube β (2*(m*b^j)))
    V K E (D * log b) c

lemma first_side (hb : 1 ≤ b) (hr : 1 ≤ r) (h : b^i ≤ r^j) :
    ∃ k ≤ j, b^i ≤ r^k ∧ r^k ≤ r*b^i := by
  have he : ∃ k, b^i ≤ r^k := ⟨j,h⟩
  let k := Nat.find he
  refine ⟨k,Nat.find_min' he h,Nat.find_spec he,?_⟩
  have hbi : 1 ≤ b^i := Nat.one_le_of_lt (pow_pos (show 0 < b from hb) _)
  have hk : ∀ l < k, r^l < b^i := fun _ hl => Nat.lt_of_not_ge (Nat.find_min he hl)
  generalize k = l at hk ⊢
  cases l with
  | zero => rw [pow_zero]; exact Nat.mul_pos hr hbi
  | succ l =>
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (hk l (Nat.lt_succ_self _)).le

lemma log_gap (hb : 1 ≤ b) (hr : 1 ≤ r) (h : b^i ≤ r^j) (h' : r^j ≤ r*b^i) :
    0 ≤ (j:ℝ)*log r - i*log b ∧ (j:ℝ)*log r - i*log b ≤ log r := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have hp' : (0:ℝ) < r := by exact_mod_cast hr
  have h₁ := Real.log_le_log (pow_pos hp i) (show (b:ℝ)^i ≤ (r:ℝ)^j by exact_mod_cast h)
  have h₂ := Real.log_le_log (pow_pos hp' j) (show (r:ℝ)^j ≤ r*(b:ℝ)^i by exact_mod_cast h')
  rw [Real.log_pow,Real.log_pow] at h₁
  rw [Real.log_pow,Real.log_mul hp'.ne' (pow_pos hp _).ne',Real.log_pow] at h₂
  constructor <;> linarith

def budget (r : ℕ) (K E : ℝ) :=
  (2*(r:ℝ)-1)^4 * (141/2 * log K + 17*E) + 17*E

theorem signal_bound (hm : 0 < m) (hb : 1 ≤ b) (hK : 1 ≤ K) (hE : 0 ≤ E)
    (hx : 1 ≤ x) (hstop : x ≤ K) (h : b^i ≤ r^j) (h' : r^j ≤ r*b^i)
    (hf : Boxes x V (cube β (m*b^i)) (cube β (2*(m*b^i))) v E)
    (hg : Boxes y V (cube β (m*r^j)) (cube β (2*(m*r^j))) w E) :
    log x ≤ logBound K (budget r K E) ∧ log y ≤ logBound K (budget r K E) := by
  have hp : 0 < m*b^i := Nat.mul_pos hm (pow_pos hb i)
  have hs : signal β (m*r^j) ≤ (2*(r:ℝ)-1)^4 * signal β (m*b^i) := by
    apply signal_le β hp (Nat.mul_le_mul_left _ h)
    exact_mod_cast (show m*r^j ≤ r*(m*b^i) from
      (Nat.mul_le_mul_left m h').trans_eq (by ring))
  have hl := Real.log_le_log (zero_lt_one.trans_le hx) hstop
  have hu : signal β (m*b^i) ≤ 141/2 * log K + 17*E :=
    (defect hf).2.trans (by linarith)
  have hd : 39/2 * log y - 17*E ≤ signal β (m*r^j) := (defect hg).1
  have hq := hd.trans (hs.trans (mul_le_mul_of_nonneg_left hu (by positivity)))
  have ht := Real.log_nonneg hK
  have hv : 0 ≤ budget r K E := by unfold budget; positivity
  unfold budget at hv
  unfold logBound budget
  constructor <;> linarith

def meshError (r : ℕ) (D K E c c' H H' : ℝ) :=
  allowance K (budget r K E) c H + allowance K (budget r K E) c' H' + D*log r

theorem earlier (hm : 0 < m) (hb : 1 ≤ b) (hr : 1 ≤ r)
    (hK : 1 ≤ K) (hE : 0 ≤ E) (hD : 0 ≤ D)
    {A B v w : ℕ → ℝ} (hstop : A i ≤ K) (h : b^i ≤ r^j)
    (hf : ∀ l ≤ i, 1 ≤ A l ∧
      Boxes (A l) V (cube β (m*b^l)) (cube β (2*(m*b^l))) (v l) E ∧
      |β + c * log β - l * (D * log b) - (A l + c * log (A l))| ≤ H)
    (hg : ∀ l ≤ j, 1 ≤ B l ∧
      Boxes (B l) V (cube β (m*r^l)) (cube β (2*(m*r^l))) (w l) E ∧
      |β + c' * log β - l * (D * log r) - (B l + c' * log (B l))| ≤ H') :
    |(c-c') * log β| ≤ meshError r D K E c c' H H' := by
  obtain ⟨k,hk,h₁,h₂⟩ := first_side hb hr h
  obtain ⟨hx,hp,hz⟩ := hf i le_rfl
  obtain ⟨hy,hp',hz'⟩ := hg k hk
  obtain ⟨hl,hl'⟩ := signal_bound hm hb hK hE hx hstop h₁ h₂ hp hp'
  obtain ⟨ht,hu⟩ := log_gap hb hr h₁ h₂
  rw [show (c-c') * log β =
    ((β + c * log β - i * (D * log b)) - (β + c' * log β - k * (D * log r))) -
    D * (k*log r - i*log b) by ring]
  refine (abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (clock_bound hx hl hz) (clock_bound hy hl' hz'))) ?_)
  rw [abs_of_nonneg (mul_nonneg hD ht)]
  exact mul_le_mul_of_nonneg_left hu hD

/-- The measured logarithmic coefficient agrees across schedules
with different integer scale factors. No common terminal subgrid or
continuum comparison of partition functions is assumed. -/
theorem Mesh.unique (hm : 0 < m) (hb : 1 ≤ b) (hr : 1 ≤ r) (hD : 0 ≤ D)
    (h : Mesh m b V K E D c) (h' : Mesh m r V K E D c') : c = c' := by
  unfold Mesh at h h'
  obtain ⟨β₀,H,hs⟩ := h.starts
  obtain ⟨β₁,H',hs'⟩ := h'.starts
  by_contra hc
  have ht := abs_pos.mpr (sub_ne_zero.mpr hc)
  let J := max (meshError r D K E c c' H H') (meshError b D K E c' c H' H)
  let β := max (max β₀ β₁) (Real.exp (J / |c-c'| + 1))
  obtain ⟨i,A,v,hi,hf⟩ := hs β ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨j,B,w,hj,hg⟩ := hs' β ((le_max_right _ _).trans (le_max_left _ _))
  have hcmp : |(c-c') * log β| ≤ J := by
    rcases le_total (b^i) (r^j) with hl | hl
    · exact (earlier hm hb hr h.hK h.hE hD hi hl hf hg).trans (le_max_left _ _)
    · rw [← abs_neg,← neg_mul,neg_sub]
      exact (earlier hm hr hb h.hK h.hE hD hj hl hg hf).trans (le_max_right _ _)
  have hβ := Real.log_le_log (Real.exp_pos (J / |c-c'| + 1))
    (show Real.exp (J / |c-c'| + 1) ≤ β from le_max_right _ _)
  rw [Real.log_exp] at hβ
  have hh : J < log β * |c-c'| := (div_lt_iff₀ ht).mp (by linarith)
  rw [abs_mul,mul_comm] at hcmp
  exact hh.not_ge ((mul_le_mul_of_nonneg_right (le_abs_self _) ht.le).trans hcmp)

end Mettapedia.QuantumTheory.YangMills.CouplingDrift.Signal
