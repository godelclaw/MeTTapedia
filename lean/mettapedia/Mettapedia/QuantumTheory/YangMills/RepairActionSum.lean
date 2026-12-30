import Mettapedia.QuantumTheory.YangMills.RepairAction

/-!
# Assigned Wilson action on finite face and draw lists

It suffices to include each high input face in positive
orientation. The comparison reads every ordered pair at each flagged
base. One large input face there covers all the subthreshold reads.
Draws and output flags are counted in their own lists.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Quaternion RealInnerProductSpace Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme.Action

open CenteredConnectors CenteredWords SU2CenteredBlock CenteredTileBound
open CenteredTileBound.Exchange
open CenteredTileBound.Excess (Layer)
open SU2WilsonBlockPilot (SU2)

variable {c t r α a η : ℝ} {n : Axis → ℕ} (U : Field (Box n) SU2)
  (X : Axis → Axis → Finset (Box n))

def count (X : Axis → Axis → Finset (Box n)) : ℝ :=
  ∑ i, ∑ j, (#(X i j) : ℝ)

def seeded (η t : ℝ) (i j : Axis) :=
  (X i j).filter fun x => η*t ≤ front U x i j

theorem seed_count (η t : ℝ) :
    t^2 * count (seeded U X η t) =
      ∑ i, ∑ j, ∑ x ∈ X i j, seed η t (front U x i j) := by
  rw [mul_comm]
  simp only [seed,count,sum_mul,← sum_filter,seeded,sum_const,nsmul_eq_mul]

theorem coverage (ht : 0 ≤ t) (S : Finset (Box n))
    (hw : ∀ x ∈ S, ∃ i j, t < front U x i j)
    (hx : ∀ x ∈ S, ∀ i j, i < j → t < front U x i j → x ∈ X i j) :
    t * faces U S 1 ≤ 16 * ∑ i, ∑ j, ∑ x ∈ X i j, linear t (front U x i j) := by
  let p (i j : Axis) (x : Box n) := if x ∈ X i j then linear t (front U x i j) else 0
  have hp (i j x) : 0 ≤ p i j x := by
    have hu := front_nn U x i j
    unfold p linear
    split_ifs <;> positivity
  have he (x) (hs : x ∈ S) (i j) (hu : t < front U x i j) :
      t * front U x i j ≤ ∑ k, ∑ l, p k l x := by
    have hh (k l) (hkl : k < l) (h : t < front U x k l) :
        t * front U x k l ≤ ∑ a, ∑ b, p a b x := by
      have hh : p k l x = t * front U x k l := by
        simp only [p,linear,ite_eq_left (hx x hs k l hkl h),ite_eq_left h]
      rw [← hh]
      exact (single_le_sum (f := fun b => p k b x) (fun b _ => hp k b x)
        (mem_univ l)).trans (single_le_sum (fun a _ => sum_nonneg fun b _ => hp a b x) (mem_univ k))
    rcases lt_trichotomy i j with hij|rfl|hji
    · exact hh _ _ hij hu
    · have h1 : face (unit n) U x (i,false) (i,false) = 1 := by unfold face; group
      have h0 : front U x i i = 0 := by simp [front,curve,h1,gap]
      exact False.elim (ht.not_gt (h0 ▸ hu))
    · rw [front_swap U x j i] at hu ⊢
      exact hh _ _ hji hu
  simp only [faces,pow_one]
  rw [reorder,mul_sum]
  calc
    _ ≤ ∑ x ∈ S, 16 * ∑ i, ∑ j, p i j x := by
      refine sum_le_sum fun x hs => ?_
      obtain ⟨k,l,hu⟩ := hw x hs
      conv_lhs => simp only [mul_sum]
      refine le_trans (b := ∑ _i : Axis, ∑ _j : Axis, ∑ i, ∑ j, p i j x)
        (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) ?_
      · rcases lt_or_ge t (front U x i j) with h|h
        · exact he x hs i j h
        · exact (mul_le_mul_of_nonneg_left (h.trans hu.le) ht).trans (he x hs k l hu)
      · simp only [Axis, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum,← reorder]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_)
        (by norm_num)
      unfold p
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.mp hx).2) fun x _ _ => ?_
      have hu := front_nn U x i j
      unfold linear
      split <;> positivity

def inputSum (c α t : ℝ) (f : Axis → Axis → Box n → Color) :=
  ∑ i, ∑ j, ∑ x ∈ X i j, input U c α t x i j (f i j x)

/-- Count input seeds per face and charge the linear price per base. -/
theorem input_total (hc : 0 ≤ c) (ht : 0 ≤ t) (hη : 0 ≤ η) (ha : 0 ≤ a)
    (ha₀ : a ≤ c*η^2/4) (ha₁ : a ≤ α/64)
    (S : Finset (Box n)) (hw : ∀ x ∈ S, ∃ i j, t < front U x i j)
    (hx : ∀ x ∈ S, ∀ i j, i < j → t < front U x i j → x ∈ X i j)
    (f : Axis → Axis → Box n → Color)
    (hf : ∀ i j, ∀ x ∈ X i j, Real.sqrt c * ‖f i j x‖ ≤ min (c*η*t/4) (α*t/2)) :
    a * (t^2*count (seeded U X η t) + t * faces U S 1) ≤ inputSum U X c α t f := by
  let L := ∑ i, ∑ j, ∑ x ∈ X i j, linear t (front U x i j)
  have he : a * (t * faces U S 1) ≤ α/4 * L := by
    have hh : t * faces U S 1 ≤ 16 * L := coverage U X ht S hw hx
    have hL : 0 ≤ L := by linarith only [hh,mul_nonneg ht (faces_nn U S 1)]
    linarith only [mul_le_mul_of_nonneg_left hh ha,mul_le_mul_of_nonneg_right ha₁ hL]
  rw [mul_add,seed_count]
  apply (add_le_add le_rfl he).trans
  unfold L inputSum
  simp only [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun x hx =>
    input_bound U hc (by linarith only [ha,ha₁]) ht hη ha₀ (by linarith only [ha,ha₁])
      x i j _ (le_min_iff.mp (hf i j x hx)).1 (le_min_iff.mp (hf i j x hx)).2

variable {Z : Type*} (q : Z → ℍ) (v : Z → SU2)

def mass (Y : Finset Z) := ∑ i ∈ Y, draw (q i) (v i) ^ 2

/-- All assigned draw rows are included. Only the sublist Y
needs to exceed both the threshold and its own dual test. -/
theorem noise_total (ht : 0 ≤ t) (ha : 0 ≤ a) (ha' : a ≤ 1/4) {Y A : Finset Z}
    (hy : Y ⊆ A) (z : Z → Color) (hq : ∀ i ∈ A, ‖q i‖ ≤ 1)
    (hz : ∀ i ∈ Y, max t ‖z i‖ ≤ draw (q i) (v i)) :
    a * (t^2*#Y + mass q v Y) ≤ ∑ i ∈ A, noiseRow (q i) (v i) (z i) := by
  have hh : t^2 * #Y ≤ mass q v Y := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => pow_le_pow_left₀ ht ((le_max_left _ _).trans (hz i hi)) _
  have hm := (show 0 ≤ t^2 * #Y by positivity).trans hh
  calc
    _ ≤ mass q v Y / 2 := by
      linarith only [mul_le_mul_of_nonneg_right ha' hm,mul_le_mul_of_nonneg_left hh ha]
    _ ≤ ∑ i ∈ Y, noiseRow (q i) (v i) (z i) := by
      rw [mass,sum_div]
      exact sum_le_sum fun i hi =>
        noise_seed (hq i (hy hi)) ((le_max_right _ _).trans (hz i hi))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hy fun i hi _ =>
      le_trans (by positivity) (noise_bound (hq i hi) _ _)

def highSum (c α r : ℝ) :=
  ∑ i, ∑ j, ∑ x ∈ X i j, highRow U c α r x i j

def lowSum (c : ℝ) :=
  ∑ i, ∑ j, ∑ x ∈ X i j, lowRow U c x i j

theorem low_total (hc : 0 ≤ c) (hl : ∀ i j, ∀ x ∈ X i j, front U x i j ≤ r) :
    -(count X * (c*r^4/8)) ≤ lowSum U X c := by
  simp only [lowSum,count,sum_mul,← sum_neg_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have h := sum_le_sum (s := X i j) fun x hx => lowRow_le U hc (hl i j x hx)
  simpa only [sum_const,nsmul_eq_mul,mul_neg] using h

theorem large_chords (ht : 0 ≤ t) (hr : t ≤ r)
    (hv : ∀ i j, ∀ x ∈ X i j, r < front U x i j) :
    t^2 * count X ≤ r * ∑ i, ∑ j, ∑ x ∈ X i j, front U x i j := by
  simp only [count,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun x hx => by
    rw [sq]
    exact mul_le_mul hr (hr.trans (hv i j x hx).le) ht (ht.trans hr)

theorem base_count (S : Finset (Box n)) (hw : ∀ x ∈ S, ∃ i j, x ∈ X i j) :
    (#S : ℝ) ≤ count X := by
  have hh : S ⊆ univ.biUnion (fun i => univ.biUnion (X i)) := by
    simpa [Finset.subset_iff] using hw
  have h : #S ≤ ∑ i, ∑ j, #(X i j) :=
    (card_le_card hh).trans (card_biUnion_le.trans
      (sum_le_sum fun _ _ => card_biUnion_le))
  unfold count
  exact_mod_cast h

variable {k m : ℕ} {D : Scheme k} {x y : Layer} {w ν M s : ℝ}

def lossFactor (D : Scheme k) (m : ℕ) (w c : ℝ) :=
  c/(2*ratio D.q) * (1 + noisePrice k + D.priceAt m w)

theorem output_total (h : D.FlagTransport t w m x y ν)
    (L : Axis → Axis → Finset (Box y.n)) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (ha' : a ≤ c/2 - α) (ht : 0 ≤ t) (ht' : t ≤ 1) (hr : t ≤ r) (hr' : r ≤ 2*t)
    (hν : ν ≤ M) (hs : (#y.sites : ℝ) ≤ s)
    (hg : ∀ i j, L i j ⊆ y.sites) (hv : ∀ i j, ∀ z ∈ L i j, r < front y.U z i j) :
    a * (t^2 * count L) ≤ highSum y.U L c α r +
      lossFactor D m w c * Real.sqrt t *
        (t^2*s + t*faces x.U x.sites 1 + M + faces x.U x.sites 3) := by
  have h0 := large_chords y.U L ht hr hv
  have h1 := mul_le_mul_of_nonneg_left h0 ha
  have h2 := le_trans (show 0 ≤ t^2 * count L by unfold count; positivity) h0
  have h3 := mul_le_mul_of_nonneg_right ha' h2
  rw [← mul_assoc (c/2 - α)] at h3
  apply (h1.trans h3).trans
  refine (h.highRows (α := α) L hc ht ht' (ht.trans hr) hr' hν hs hg hv).trans
    (add_le_add le_rfl ?_)
  have hp := ratio_pos D.base_pos
  have hn := price_pos k
  have hm := h.noise_nonneg.trans hν
  have h4 := le_trans (Nat.cast_nonneg _) hs
  have h5 := mul_nonneg ht (faces_nn x.U x.sites 1)
  have h6 := faces_nn x.U x.sites 3
  have h7 : 0 ≤ D.priceAt m w := le_trans (by positivity) (D.priceAt_lower m w)
  let Q := t^2*s + t*faces x.U x.sites 1 + M + faces x.U x.sites 3
  have hh : (t*faces x.U x.sites 1 + faces x.U x.sites 3)/2 +
      noisePrice k*M + D.priceAt m w * t^2*s ≤ (1 + noisePrice k + D.priceAt m w)*Q := by
    have h8 : 0 ≤ t^2*s := by positivity
    have hm' : M ≤ Q := by unfold Q; linarith only [h8,h5,h6]
    have hs' : t^2*s ≤ Q := by unfold Q; linarith only [hm,h5,h6]
    have hl : (t*faces x.U x.sites 1 + faces x.U x.sites 3)/2 ≤ Q := by
      unfold Q
      linarith only [hm,h5,h6,h8]
    linarith only [hl,mul_le_mul_of_nonneg_left hm' hn.le,mul_le_mul_of_nonneg_left hs' h7]
  apply (mul_le_mul_of_nonneg_left hh
    (show 0 ≤ c/(2*ratio D.q)*Real.sqrt t by positivity)).trans
  unfold lossFactor Q
  exact le_of_eq (by ring)

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme.Action
