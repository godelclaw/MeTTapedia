import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic

/-!
# Deletion ratios and connected coefficients on a finite history

In a history expansion a vertex is a local factor, including a kernel
normalizer whenever it depends on integrated variables. Removing a connected
set also removes its neighbours. The proof uses the total weighted activity
at a root, independently of the size and number of layers of the graph.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 4096
noncomputable section
open Finset Metric
namespace Mettapedia.QuantumTheory.YangMills.WilsonHistoryExpansion

variable {ι : Type*} [DecidableEq ι]

/-- Root decomposition of the complex partition function. The component
list at a root can depend on the current active set. -/
structure Deletion (Z : Finset ι → ℂ) (r δ : ℝ) where
  empty : Z ∅ = 1
  parts : Finset ι → ι → Finset (Finset ι)
  rest : Finset ι → Finset ι → Finset ι
  weight : Finset ι → ℂ
  sub : ∀ S i, i ∈ S → ∀ A ∈ parts S i, rest S A ⊆ S.erase i
  split : ∀ S i, i ∈ S → Z S - Z (S.erase i) =
    ∑ A ∈ parts S i, weight A * Z (rest S A)
  budget : ∀ S i, i ∈ S →
    ∑ A ∈ parts S i, ‖weight A‖ * r ^ ((S.erase i).card - (rest S A).card) ≤ δ

section Gas
variable {Z : Finset ι → ℂ} {r δ : ℝ} (D : Deletion Z r δ)
  (hr : 1 ≤ r) (hd : δ ≤ 1/2) (hpay : 1 ≤ r * (1-δ))

include D in
lemma erase_error {S : Finset ι} {i : ι} (hi : i ∈ S)
    (ih : ∀ T ⊆ S.erase i, ‖Z T‖ ≤ r ^ ((S.erase i).card - T.card) * ‖Z (S.erase i)‖) :
    ‖Z S - Z (S.erase i)‖ ≤ δ * ‖Z (S.erase i)‖ := by
  rw [D.split S i hi]
  refine (norm_sum_le _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (D.budget S i hi) (norm_nonneg _))
  rw [sum_mul]
  apply sum_le_sum
  intro A hA
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ih _ (D.sub S i hi A hA)) (norm_nonneg _)

include D hr hpay in
theorem deletion_bound (S : Finset ι) :
    ∀ T ⊆ S, ‖Z T‖ ≤ r ^ (S.card - T.card) * ‖Z S‖ := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro T hT
    by_cases h : S ⊆ T
    · simp [Subset.antisymm h hT]
    obtain ⟨i,hi,hit⟩ := Finset.not_subset.mp h
    have hu := ih (S.erase i) (erase_ssubset hi)
    have ht := hu T (subset_erase.mpr ⟨hT,hit⟩)
    have hb := erase_error D hi hu
    have he : ‖Z (S.erase i)‖ ≤ r * ‖Z S‖ := by
      have hh := norm_sub_norm_le (Z (S.erase i)) (Z S)
      rw [norm_sub_rev] at hh
      have hlo : (1-δ)*‖Z (S.erase i)‖ ≤ ‖Z S‖ := by linarith
      calc
        _ ≤ r*(1-δ)*‖Z (S.erase i)‖ := le_mul_of_one_le_left (norm_nonneg _) hpay
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlo (by linarith)
    have hc : T.card ≤ (S.erase i).card := card_le_card (subset_erase.mpr ⟨hT,hit⟩)
    have hn := card_erase_add_one hi
    have heq : S.card - T.card = (S.erase i).card - T.card + 1 := by omega
    rw [heq,pow_succ,mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_left he (pow_nonneg (by linarith) _))

include D hr hpay in
theorem zero_free (S : Finset ι) : Z S ≠ 0 := by
  intro h
  have hh := deletion_bound D hr hpay S ∅ (empty_subset _)
  norm_num [D.empty,h] at hh

include D hr hd hpay in
theorem log_ratio {S : Finset ι} {i : ι} (hi : i ∈ S) :
    ‖Z S / Z (S.erase i) - 1‖ ≤ δ ∧
    ‖Complex.log (Z S / Z (S.erase i))‖ ≤ 3/2 * δ := by
  have hn := zero_free D hr hpay (S.erase i)
  have he : ‖Z S / Z (S.erase i) - 1‖ ≤ δ := by
    rw [div_sub_one hn,norm_div,div_le_iff₀ (norm_pos_iff.mpr hn)]
    exact erase_error D hi (deletion_bound D hr hpay _)
  refine ⟨he, ?_⟩
  have h := Complex.norm_log_one_add_half_le_self (he.trans hd)
  rw [add_sub_cancel] at h
  exact h.trans (by gcongr)

end Gas

/-- Alternating deletion difference. At zero this picks exactly the terms
whose active set is the supplied list (with no repeated indices). -/
def mixed (F : (ι → ℂ) → ℂ) : List ι → (ι → ℂ) → ℂ
  | [], x => F x
  | i :: l, x => mixed F l (Function.update x i 1) - mixed F l (Function.update x i 0)

def Inside (R : ι → ℝ) (x : ι → ℂ) : Prop := ∀ i, ‖x i‖ < R i

lemma inside_update {R : ι → ℝ} {x : ι → ℂ} (hx : Inside R x) (i : ι) {z : ℂ} (hz : ‖z‖ < R i) :
    Inside R (Function.update x i z) := by
  intro j
  by_cases h : j = i
  · simpa [h]
  · simpa [Function.update_of_ne h] using hx j

/-- One factor of two per deletion, with the disk gain paid independently
in each variable. Only separate differentiability is used. -/
theorem mixed_bound (F : (ι → ℂ) → ℂ) {R : ι → ℝ} {M : ℝ} (hR : ∀ i, 1 < R i)
    (hf : ∀ x, Inside R x → ∀ i, DifferentiableOn ℂ (fun z => F (Function.update x i z)) (ball 0 (R i)))
    (hb : ∀ x, Inside R x → ‖F x‖ ≤ M) (l : List ι) (hl : l.Nodup) :
    ∀ x, Inside R x → ‖mixed F l x‖ ≤ M * (l.map (fun j => 2 / R j)).prod := by
  have hz (i : ι) : (0:ℂ) ∈ ball (0:ℂ) (R i) := by simp; linarith [hR i]
  have ho (i : ι) : (1:ℂ) ∈ ball (0:ℂ) (R i) := by simpa using hR i
  have hu {x : ι → ℂ} (hx : Inside R x) (i : ι) {z : ℂ} (h : z ∈ ball (0:ℂ) (R i)) :=
    inside_update hx i (show ‖z‖ < R i by simpa using h)
  have hs (m : List ι) (x : ι → ℂ) (hx : Inside R x) (i : ι) (hi : i ∉ m) :
      DifferentiableOn ℂ (fun z => mixed F m (Function.update x i z)) (ball 0 (R i)) := by
    induction m generalizing x with
    | nil => exact hf x hx i
    | cons j m ih =>
      simp only [List.mem_cons,not_or] at hi
      simp only [mixed,Function.update_comm hi.1]
      exact (ih _ (hu hx j (ho j)) hi.2).sub (ih _ (hu hx j (hz j)) hi.2)
  induction l with
  | nil => simpa [mixed]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    intro x hx
    let g (z : ℂ) := mixed F l (Function.update x i z)
    have hg : Set.MapsTo g (ball (0:ℂ) (R i)) (closedBall (g 0) (2 * (M * (l.map (fun j => 2 / R j)).prod))) := by
      intro z h
      rw [mem_closedBall,dist_eq_norm,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (ih hl _ (hu hx i h)) (ih hl _ (hu hx i (hz i))))
    have hh := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hs l x hx i hi) hg (ho i)
    rw [dist_eq_norm,dist_zero_right,norm_one,mul_one] at hh
    simp only [mixed,List.map_cons,List.prod_cons]
    exact hh.trans_eq (by ring)

/-- The deletion logarithm is single-valued on the whole polydisk. The
first vertex may be chosen in the support of the desired coefficient,
so that deleting it drops out of the alternating sum. -/
theorem connected_log_bound {Z : (ι → ℂ) → Finset ι → ℂ} {r δ : ℝ} {R : ι → ℝ}
    (hR : ∀ i, 1 < R i) (hr : 1 ≤ r) (hd : δ ≤ 1/2) (hpay : 1 ≤ r * (1-δ))
    (D : ∀ x, Inside R x → Deletion (Z x) r δ)
    (hz : ∀ S x, Inside R x → ∀ i,
      DifferentiableOn ℂ (fun z => Z (Function.update x i z) S) (ball 0 (R i)))
    (S : Finset ι) (a : ι) (ha : a ∈ S) (l : List ι) (hl : l.Nodup) :
    ‖mixed (fun x => Complex.log (Z x S / Z x (S.erase a))) l 0‖ ≤
      3/2 * δ * (l.map (fun j => 2 / R j)).prod := by
  refine mixed_bound _ hR ?_ (fun x hx => (log_ratio (D x hx) hr hd hpay ha).2) l hl 0 ?_
  · intro x hx i
    have hu (z : ℂ) (h : z ∈ ball (0:ℂ) (R i)) :=
      inside_update hx i (show ‖z‖ < R i by simpa using h)
    apply DifferentiableOn.clog
    · exact (hz S x hx i).div (hz _ x hx i)
        (fun z h => zero_free (D _ (hu z h)) hr hpay _)
    · intro z h
      apply Complex.ball_one_subset_slitPlane
      rw [mem_ball,dist_eq_norm]
      exact lt_of_le_of_lt (log_ratio (D _ (hu z h)) hr hd hpay ha).1 (by linarith)
  · intro i
    simpa using (lt_trans zero_lt_one (hR i))

/-- The dyadic choice admits a deletion of 65536 neighbours at a factor
of at most two per component vertex. -/
theorem history_reserve :
    let r : ℝ := 1 + 1/131072
    let δ : ℝ := 1/262144
    1 ≤ r ∧ δ ≤ 1/2 ∧ 1 ≤ r * (1-δ) ∧ r ^ 65536 ≤ 2 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have he : (1:ℝ) + 1 / 131072 ≤ Real.exp (1/131072) := by
    rw [add_comm]; exact Real.add_one_le_exp _
  apply le_trans (pow_le_pow_left₀ (by norm_num) he 65536)
  rw [← Real.exp_nat_mul]
  have h := Real.exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
  convert! h using 2 <;> norm_num


private lemma index_le (n : ℕ) : (n:ℝ) + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    linarith [show (0:ℝ) ≤ n by positivity]

/-- Price of all size n+1 histories containing a given output link.
The eighteen powers account for the location of a top factor and the
derivatives of the re-extracted term on its connected hull. -/
def spatialPrice (β : ℝ) (n : ℕ) : ℝ :=
  2^117 * ((n:ℝ)+1)^18 * (2^98)^(n+1) * β^n

theorem spatialPrice_le {β : ℝ} (hb : 0 ≤ β) (n : ℕ) :
    spatialPrice β n ≤ 2^215 * (2^116 * β)^n := by
  unfold spatialPrice
  apply le_trans (b := (2:ℝ)^117 * (2^n)^18 * (2^98)^(n+1) * β^n)
  · gcongr; exact index_le n
  · rw [mul_pow, pow_succ, ← pow_mul, Nat.mul_comm n, pow_mul,
        show (116:ℕ) = 18+98 from rfl, pow_add, mul_pow]
    ring_nf
    exact le_rfl

/-- The deletion budget uses at most 2^(32k) components and a
neighbourhood cost 2^k against the scaled activity 2^(-59k). -/
theorem activity_budget (N : ℕ) :
    (∑ n ∈ range N, ((2:ℝ)^32 * 2 * (1/2^59))^(n+1)) ≤ 1/262144 := by
  let a := (2:ℝ)^32 * 2 * (1/2^59)
  have ha : a ≤ 1/2 := by norm_num [a]
  have hp : 0 ≤ a := by norm_num [a]
  calc
    _ ≤ ∑ n ∈ range N, (1/2:ℝ)^n * a := by
      exact sum_le_sum fun n _ => by
        change a^(n+1) ≤ _
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp ha n) hp
    _ ≤ 2 * a := by rw [← sum_mul]; gcongr; exact sum_geometric_two_le _
    _ ≤ _ := by norm_num [a]

omit [DecidableEq ι] in
/-- Cardinal input to the root recurrence. The count is for connected
sets through one specified vertex. No count of all vertex sets occurs. -/
theorem component_budget (P : Finset (Finset ι)) (w : Finset ι → ℂ) (d : Finset ι → ℕ)
    (N : ℕ) (hs : ∀ A ∈ P, 1 ≤ A.card ∧ A.card ≤ N)
    (hc : ∀ k, (P.filter (fun A => A.card = k)).card ≤ (2^32)^k)
    (hw : ∀ A ∈ P, ‖w A‖ ≤ (1/2^59:ℝ)^A.card)
    (hd : ∀ A ∈ P, d A ≤ 65536*A.card) :
    (∑ A ∈ P, ‖w A‖ * (1+1/131072:ℝ)^(d A)) ≤ 1/262144 := by
  let f := fun A => ‖w A‖ * (1+1/131072:ℝ)^(d A)
  have he : (∑ A ∈ P, f A) =
      ∑ n ∈ range N, ∑ A ∈ P with A.card = n+1, f A := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro A hA
    have hh := hs A hA
    rw [sum_eq_single_of_mem (A.card-1) (mem_range.mpr (by omega))]
    · rw [ite_eq_left (by omega)]
    · intro n _ hn
      rw [ite_eq_right (by omega)]
  change (∑ A ∈ P, f A) ≤ _
  rw [he]
  refine le_trans ?_ (activity_budget N)
  apply sum_le_sum
  intro n _
  let B := P.filter (fun A => A.card = n+1)
  have hm (A : Finset ι) (ha : A ∈ B) :
      f A ≤ (1/2^59:ℝ)^(n+1)*2^(n+1) := by
    obtain ⟨hA,hk⟩ := mem_filter.mp ha
    rw [← hk]
    apply mul_le_mul (hw A hA) _ (by positivity) (by positivity)
    apply le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1+1/131072) (hd A hA))
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) history_reserve.2.2.2 _
  apply (sum_le_sum hm).trans
  rw [sum_const,nsmul_eq_mul]
  have hcard : (B.card:ℝ) ≤ ((2:ℝ)^32)^(n+1) := by exact_mod_cast hc (n+1)
  exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤
    (1/2^59:ℝ)^(n+1)*2^(n+1))).trans_eq (by rw [mul_pow,mul_pow]; ring)

/-- The tag has to cross each intervening layer. This is the summed
gain after paying the support, the cycle radii and both response orders.
The lower size cut is essential. -/
theorem spatial_gain {β : ℝ} (hb : 0 ≤ β) (hs : β ≤ 1/2^384)
    {j : ℕ} (hj : 1 ≤ j) (N : ℕ) :
    (∑ n ∈ range N, spatialPrice β (j+n)) ≤ ((1:ℝ)/2^52)^j := by
  let a := (2:ℝ)^116 * β
  have ha : a ≤ 1/2^268 := by
    exact (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2^116)).trans (by norm_num)
  have hp : 0 ≤ a := by unfold a; positivity
  calc
    _ ≤ ∑ n ∈ range N, 2^215*a^j * (1/2:ℝ)^n := by
      apply sum_le_sum
      intro n _
      apply (spatialPrice_le hb _).trans
      rw [pow_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp (ha.trans (by norm_num)) n)
        (by positivity)
    _ ≤ 2^215*a^j * 2 := by rw [← mul_sum]; gcongr; exact sum_geometric_two_le _
    _ = 2^216 * a^j := by ring
    _ ≤ (2^216:ℝ)^j * (1/2^268)^j := by
      exact mul_le_mul (le_self_pow₀ (by norm_num) (by omega)) (pow_le_pow_left₀ hp ha j)
        (by positivity) (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

/-- Two matched boxes can differ only on the two tails once the short
terms have been paired. The factor 2048 covers both periods and both
ends of the increment, including the first layer of unpinned links. -/
theorem period_tail {β : ℝ} (hb : 0 ≤ β) (hs : β ≤ 1/2^384)
    (m N : ℕ) :
    (∑ n ∈ range N, (2048:ℝ) * (2^97*β)^(m+n)) ≤ 4096 * ((1:ℝ)/2^287)^m := by
  have h : (2:ℝ)^97*β ≤ 1/2^287 :=
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2^97)).trans (by norm_num)
  calc
    _ ≤ ∑ n ∈ range N, (2048:ℝ) * (1/2^287)^m * (1/2)^n := by
      apply sum_le_sum
      intro n _
      rw [pow_add, ← mul_assoc]
      gcongr
      exact h.trans (by norm_num)
    _ ≤ 2048 * (1/2^287:ℝ)^m * 2 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_geometric_two_le N) (by positivity)
    _ = _ := by ring


/-- Sum the absolute increments after converting the per-site estimate
back to the extensive difference. The integer k can be the ceiling of
the side divided by eight. No constant grows with the history length. -/
theorem dyadic_defect {m : ℕ} (hm : 4 ≤ m) (N : ℕ) (u : ℕ → ℝ)
    (h : ∀ j ∈ range N, ∃ k : ℕ, 2^j*m ≤ 8*k ∧
      |u j| ≤ (2 * ((2:ℝ)^j*m))^4 * 4096 * ((1:ℝ)/2^287)^k) :
    |∑ j ∈ range N, u j| ≤ (1:ℝ)/2^126 := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j ∈ range N, (1/2^127:ℝ) * (1/2)^j := by
      apply sum_le_sum
      intro j hj
      obtain ⟨k,hk,hb⟩ := h j hj
      have hl : j+1 ≤ (2:ℕ)^j := by exact_mod_cast index_le j
      have hjk : j+1 ≤ 2*k := by
        have := Nat.mul_le_mul_left (2^j) hm
        omega
      have hkr : (2:ℝ)^j*m ≤ 8*k := by exact_mod_cast hk
      have hi := index_le k
      have hk' : (k:ℝ) ≤ 2^k := by linarith
      refine hb.trans ?_
      calc
        _ ≤ (2 * (8 * (2:ℝ)^k))^4 * 4096 * (1/2^287:ℝ)^k := by
          have hp := hkr.trans (mul_le_mul_of_nonneg_left hk' (by norm_num))
          gcongr
        _ = (2:ℝ)^28 * (1/2^283:ℝ)^k := by
          rw [mul_pow,mul_pow,← pow_mul,Nat.mul_comm k,pow_mul]
          have he : (1/2^283:ℝ) = 2^4 * (1/2^287:ℝ) := by norm_num
          rw [he,mul_pow]; ring
        _ ≤ (2:ℝ)^28 * (1/2:ℝ)^(155+j) := by
          rw [one_div, inv_pow, ← pow_mul, ← one_div, one_div (2:ℝ), inv_pow, ← one_div]
          gcongr
          · norm_num
          · omega
        _ = _ := by rw [pow_add]; ring
    _ ≤ 1/2^127 * (2:ℝ) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_geometric_two_le N) (by positivity)
    _ = _ := by norm_num

end Mettapedia.QuantumTheory.YangMills.WilsonHistoryExpansion
