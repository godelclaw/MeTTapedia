import Mettapedia.QuantumTheory.YangMills.CenteredCellGauge

/-!
# Nonlinear control by the centered SU(2) kernel

The signed connectors are followed in their prescribed order. Every
translated crossing is compared to the same seam link, before the mean
is formed. The resulting bound includes the zero of the path mean.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge

open CenteredConnectors CenteredWords CenteredTileBound
open WilsonPathDispersion (Letter Word)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (quaternion norm_quaternion)
open SU2WilsonForwardNoise (square)

variable {n : Axis → ℕ} {k : ℕ} {U : Field (Box (dilate k n)) SU2}
  {r : Box n → Rank} {D : Box n → ℝ}

theorem gap_inv (u : SU2) : gap u⁻¹ 1 = gap u 1 := by
  rw [← right u⁻¹ 1 u, inv_mul_cancel,one_mul,symm]

theorem gap_mul (a b c d : SU2) : gap (a*b) (c*d) ≤ gap a c + gap b d := by
  simpa only [right,left] using triangle (a*b) (c*b) (c*d)

theorem gap_one_mul (a b d : SU2) : gap (a*b) d ≤ gap a 1 + gap b d := by
  simpa only [one_mul] using gap_mul a b 1 d

theorem point_letter (k : ℕ) (x : Box n) (z : Site) (a : Letter) :
    point k n x (z + delta basis a) =
      point k n x z + delta (unit (dilate k n)) a := by
  rcases a with ⟨i,_|_⟩
  · exact point_step _ _ _ _
  · simp only [delta,ite_true]
    have h := point_step k x (z + -basis i) i
    rw [add_assoc,neg_add_cancel,add_zero] at h
    exact (eq_sub_of_add_eq h.symm).trans (sub_eq_add_neg _ _)

theorem Rooted.letter (hr : Rooted k r U) (hc : Control k U D) (hd : ∀ x, 0 ≤ D x)
    (x : Box n) {z : Site} (hz : z ∈ tile k) (a : Letter)
    (ha : z + delta basis a ∈ tile k) :
    gap (CenteredWords.read (unit _) U (point k n x z) a) 1 ≤ 4 * (k:ℝ) * D x := by
  rcases a with ⟨i,_|_⟩
  · apply hr.inside hc hd x hz i
    have := (mem_tile.mp ha i).2
    simp [delta,basis] at this
    omega
  · simp only [CenteredWords.read,ite_true,gap_inv,sub_eq_add_neg]
    have h := hr.inside hc hd x ha i (by
      have := (mem_tile.mp hz i).2
      simp [delta,basis]
      omega)
    rw [point_letter] at h
    exact h

theorem Rooted.walk (hr : Rooted k r U) (hc : Control k U D) (hd : ∀ x, 0 ≤ D x)
    (x : Box n) (w : Word) (z : Site)
    (hw : ∀ l t, w = l ++ t → z + lengthVec basis l ∈ tile k) :
    gap (run (unit _) U (point k n x z) w) 1 ≤ w.length * (4 * (k:ℝ) * D x) := by
  induction w generalizing z with
  | nil => simp [run,gap]
  | cons a w ih =>
    have h := ih (z+delta basis a) (by
      intro l t he
      simpa only [lengthVec,List.map_cons,List.sum_cons,add_assoc] using
        hw (a::l) t (by rw [he]; rfl))
    rw [point_letter] at h
    have hz : z ∈ tile k := by simpa [lengthVec] using hw [] (a::w) rfl
    have ha := hr.letter hc hd x hz a (by simpa [lengthVec] using hw [a] w rfl)
    rw [run,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm _ (4 * (k:ℝ) * D x)]
    exact (gap_one_mul _ _ _).trans (add_le_add ha h)

theorem Rooted.connector_bound (hr : Rooted k r U) (hc : Control k U D) (hd : ∀ x, 0 ≤ D x)
    (x : Box n) {p : Choice} (hp : p ∈ paths k) :
    gap (run (unit _) U (anchor k n x) (connector p)) 1 ≤
       4 * (k:ℝ) * (4 * (k:ℝ) * D x) := by
  have hh := hr.walk hc hd x (connector p) 0 (by
    intro l t he
    rw [zero_add]
    refine mem_tile.mpr fun i => ?_
    have := mem_tile.mp (mem_product.mp hp).1 i
    have := (prefix_visits p l t he i).1
    omega)
  have he : point k n x 0 = anchor k n x := by ext; simp [point]
  rw [he] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (by have := hd x; positivity))
  exact_mod_cast length_connector hp

theorem Rooted.straight (hr : Rooted k r U) (hc : Control k U D) (hd : ∀ x, 0 ≤ D x)
    (x : Box n) (i : Axis) {z : Site} (hz : z ∈ tile k) (m : ℕ)
    (hm : z i + m ≤ k) :
    gap (run (unit _) U (point k n x z) (List.replicate m (i,false))) 1 ≤
       m * (4 * (k:ℝ) * D x) := by
  induction m generalizing z with
  | zero => simp [run,gap]
  | succ m ih =>
    have hl : z i < k := by omega
    have hh := ih (in_tile hz hl) (by rw [shift,ite_eq_left rfl]; omega)
    rw [point_step] at hh
    rw [List.replicate_succ,run,Nat.cast_succ,add_mul,one_mul,add_comm ((m:ℝ) * _)]
    exact (gap_one_mul _ _ _).trans (add_le_add (hr.inside hc hd x hz i hl) hh)

theorem Rooted.straight_seam (hr : Rooted k r U) (hc : Control k U D) (hd : ∀ x, 0 ≤ D x)
    (x : Box n) (i : Axis) {z : Site} (hz : z ∈ tile k) (m : ℕ)
    (hm : k < z i + m) (hm' : m ≤ 2*k+1) :
    gap (run (unit _) U (point k n x z) (List.replicate m (i,false))) (mainLink k U (x,i)) ≤
       m * (4 * (k:ℝ) * (D x + D (x + unit n i))) +
       spread k * (D x + D (x + unit n i)) := by
  have h0 := hd x
  have h1 := hd (x + unit n i)
  induction m generalizing z with
  | zero =>
    have := mem_tile.mp hz i
    omega
  | succ m ih =>
    rw [List.replicate_succ,run,Nat.cast_succ]
    change gap (U (point k n x z,i) * run _ U (point k n x z + unit _ i) _) _ ≤ _
    rcases (mem_tile.mp hz i).2.eq_or_lt with he|hl
    · have hh := hr.straight hc hd (x + unit n i) i (seam_mem hz i) m
        (by simp only [seam, Function.update_self]; omega)
      rw [← next_cell x z i he] at hh
      have hh' := gap_mul (U (point k n x z,i)) _ (mainLink k U (x,i)) 1
        |>.trans (add_le_add (hr.across hc hd x hz i he) hh)
      rw [mul_one] at hh'
      refine hh'.trans ?_
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h0,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h1,
        mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg k)) h0]
    · have hh := ih (in_tile hz hl) (by rw [shift,ite_eq_left rfl]; omega) (by omega)
      rw [point_step] at hh
      refine (gap_one_mul _ _ _).trans ((add_le_add (hr.inside hc hd x hz i hl) hh).trans ?_)
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h1]

def pathPrice (k : ℕ) : ℝ := 40*k^2 + 8*k

theorem Rooted.path_gap (hr : Rooted k r U) (hc : Control k U D) (hd : ∀ x, 0 ≤ D x)
    (x : Box n) (i : Axis) {p : Choice} (hp : p ∈ paths k) :
    gap (path (unit _) k U (anchor k n x) (i,false) p) (mainLink k U (x,i)) ≤
      pathPrice k * (D x + D (x + unit n i)) := by
  have ht : anchor k n (x + unit n i) =
      anchor k n x + vector (unit (dilate k n)) k (i,false) := (rectangle k n).step x i
  have hl := hr.connector_bound hc hd x hp
  have hh := hr.straight_seam hc hd x i (mem_product.mp hp).1 (2*k+1)
    (by have := mem_tile.mp (mem_product.mp hp).1 i; omega) le_rfl
  have ht' := hr.connector_bound hc hd (x + unit n i) hp
  rw [← gap_inv] at ht'
  have he := (gap_one_mul _ _ _).trans (add_le_add hl hh)
  have he' := (gap_mul _ _ _ _).trans (add_le_add he ht')
  rw [mul_one] at he'
  rw [path,connector_point,← ht]
  refine he'.trans_eq ?_
  unfold pathPrice spread
  push_cast
  ring

theorem Rooted.mean_gap (hr : Rooted k r U) (hc : Control k U D) (hd : ∀ x, 0 ≤ D x)
    (x : Box n) (i : Axis) :
    ‖(rectangle k n).center U (x,i) - quaternion (mainLink k U (x,i))‖ ≤
      pathPrice k * (D x + D (x + unit n i)) := by
  let f (p : Choice) := quaternion (path (unit _) k U (anchor k n x) (i,false) p)
  let a := quaternion (mainLink k U (x,i))
  let s := paths k
  have hs : 0 < (#s : ℝ) := by exact_mod_cast card_pos.mpr (paths_available k)
  change ‖(#s : ℝ)⁻¹ • (∑ p ∈ s, f p) - a‖ ≤ _
  rw [show (#s : ℝ)⁻¹ • (∑ p ∈ s, f p) - a = (#s : ℝ)⁻¹ • ∑ p ∈ s, (f p - a) by
        rw [sum_sub_distrib,sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_sub,inv_smul_smul₀ hs.ne'],
      norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ hs]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (fun p hp => hr.path_gap hc hd x i hp)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]

theorem Rooted.draw_gap (hr : Rooted k r U) (hc : Control k U D) (hd : ∀ x, 0 ≤ D x)
    (V : Field (Box n) SU2) (x : Box n) (i : Axis) :
    gap (V (x,i)) (mainLink k U (x,i)) ≤ noise (rectangle k n) U V x i +
      2 * pathPrice k * (D x + D (x + unit n i)) := by
  let a := quaternion (mainLink k U (x,i))
  let v := quaternion (V (x,i))
  let m := (rectangle k n).center U (x,i)
  have h := approaching (V (x,i)) m
    (norm_mean_le (unit _) k U (anchor k n x) (i,false))
  have hm := hr.mean_gap hc hd x i
  have he : 1 - ‖m‖ ≤ ‖m-a‖ := by
    have := norm_le_norm_sub_add a m
    rw [norm_sub_rev] at this
    have ha : ‖a‖ = 1 := norm_quaternion _
    linarith
  change ‖v-a‖ ≤ Real.sqrt (square m (V (x,i))) + _
  refine (norm_sub_le_norm_sub_add_norm_sub v m a).trans ?_
  change ‖v - m‖ ≤ _ at h
  change ‖m-a‖ ≤ _ at hm
  linarith only [hm,he,h]

def linkPrice (k : ℕ) : ℝ := 96*k^2 + 20*k

/-- A pointwise bound on every eliminated link. At ternary side the
coefficient on the two cell curvature bounds is 116. -/
theorem Rooted.recover (hr : Rooted k r U) (hc : Control k U D) (hd : ∀ x, 0 ≤ D x)
    (V : Field (Box n) SU2) (x : Box n) {z : Site} (hz : z ∈ tile k) (i : Axis) :
    gap (U (point k n x z,i)) (replica k V x z i) ≤ noise (rectangle k n) U V x i +
      linkPrice k * (D x + D (x + unit n i)) := by
  have ha := hr.close hc hd x hz i
  have hb := hr.draw_gap hc hd V x i
  unfold replica at *
  by_cases hs : z i = k
  · rw [ite_eq_left hs] at ha ⊢
    rw [symm] at hb
    refine (triangle _ _ _).trans ((add_le_add ha hb).trans_eq ?_)
    unfold spread pathPrice linkPrice
    ring
  · rw [ite_eq_right hs] at ha ⊢
    have hn : 0 ≤ noise (rectangle k n) U V x i := Real.sqrt_nonneg _
    refine ha.trans (le_add_of_nonneg_of_le hn ?_)
    refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (hd _) (hd _))
    unfold spread linkPrice
    nlinarith [Nat.cast_nonneg (α := ℝ) k]

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge
