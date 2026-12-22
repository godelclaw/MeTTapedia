import Mettapedia.QuantumTheory.YangMills.CenteredTileSource

/-!
# Exponential curvature moments through a centered Wilson history

Use the actual Wilson prior, positive Haar kernels and the original
partition function. Insert the continuous credit at every step. The
right side depends on the inverse neighborhoods, even when the first
moment is bounded independently of volume.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Quaternion Classical BigOperators

namespace Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange

open CenteredConnectors CenteredWords SU2CenteredBlock
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)
open Mettapedia.Combinatorics.PolymerGas.CoverBox
open Mettapedia.Combinatorics.PolymerGas.CoverBox.Packing
open MeasureTheory
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open WilsonKernelTransport

variable {k : ℕ} {n : Axis → ℕ} [∀ i, NeZero (n i)]

def parents (k : ℕ) (H : Finset (Box n)) :=
  H.biUnion fun x => box (patchRadius k) (anchor k n x)

omit [∀ i, NeZero (n i)] in
theorem parents_include (k : ℕ) (H : Finset (Box n)) :
    ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ parents k H :=
  fun x hx _ hy => mem_biUnion.mpr ⟨x,hx,hy⟩

def schedule (k : ℕ) (r : List ℝ) : Schedule := r.map (fun s => (k,s))

def roots (k : ℕ) : (n : Axis → ℕ) → Finset (Box n) → (r : List ℝ) →
    Finset (Box (periods n (schedule k r)))
  | _, H, [] => H
  | _, H, _::r => roots k _ (parents k H) r

def logBill (k : ℕ) : (n : Axis → ℕ) → Finset (Box n) → List ℝ → ℝ
  | _, _, [] => 0
  | _, H, _::r => logPrice H + logBill k _ (parents k H) r

/-- All credits are inserted on the input side of the corresponding
normalized kernel. The last precision is at the head of the list. -/
def marked (k : ℕ) (β t : ℝ) : (n : Axis → ℕ) → [∀ i, NeZero (n i)] →
    Finset (Box n) → List ℝ → C(Field (Box n) SU2, ℝ)
  | n, _, _, [] => wilson (unit n) β
  | n, _, H, s::r => (rectangle k n).output s (tilted k 4 (scales k) t (parents k H)
      (marked k β t (dilate k n) (parents k H) r))

theorem output_mono {s : ℝ} {W W' : C(Field (Box (dilate k n)) SU2, ℝ)}
    (h : ∀ U, W U ≤ W' U) (V : Field (Box n) SU2) :
    (rectangle k n).output s W V ≤ (rectangle k n).output s W' V := by
  let K := (rectangle k n).kernel s
  change (∫ U, WilsonKernelTransport.joint volume K W (V,U)) ≤ ∫ U, WilsonKernelTransport.joint volume K W' (V,U)
  exact integral_mono (integrable_continuous_fun _ ((WilsonKernelTransport.joint volume K W).curry V).continuous)
    (integrable_continuous_fun _ ((WilsonKernelTransport.joint volume K W').curry V).continuous)
    (fun U => mul_le_mul_of_nonneg_right (h U) (K.positive (V,U)).le)

variable (β : ℝ) {t : ℝ} (H : Finset (Box n)) (r : List ℝ)

theorem dominates (k : ℕ) (ht : 0 ≤ t) (V : Field (Box n) SU2) :
    evolve β n (schedule k r) V ≤ marked k β t n H r V := by
  induction r generalizing n with
  | nil => exact le_rfl
  | cons s r ih =>
    rw [marked]
    refine output_mono (W := evolve β (dilate k n) (schedule k r)) (fun U => ?_) V
    have hc := (credit_bounds (scales k) U (parents k H) k 4).1
    have he := (evolve_pos β (dilate k n) (schedule k r) U).le
    exact (ih (parents k H) U).trans (le_mul_of_one_le_right
      (he.trans (ih _ _)) (Real.one_le_exp (mul_nonneg ht hc)))

theorem marked_bound (hk : 1 ≤ k) (ht : 0 ≤ t) (hs : ∀ s ∈ r, t * noisePrice k ≤ s/4) :
    moment k (scales k) t H (marked k β t n H r) ≤ Real.exp (logBill k n H r) *
      moment k (scales k) t (roots k n H r) (wilson (unit (periods n (schedule k r))) β) := by
  induction r generalizing n with
  | nil => rw [logBill,Real.exp_zero,one_mul]; exact le_rfl
  | cons s r ih =>
    have h := hs s List.mem_cons_self
    have hsp : 0 ≤ s := by linarith only [h,mul_nonneg ht (price_pos k).le]
    have hn (U) : 0 ≤ marked k β t (dilate k n) (parents k H) r U :=
      (evolve_pos β _ _ U).le.trans (dominates β _ _ k ht U)
    rw [marked, logBill, Real.exp_add, mul_assoc]
    exact (integrated (scales k) (scales k) H (parents k H) hk (scales_small k)
      (follows_self _) (scales_radius hk) (parents_include k H) hsp ht h hn).trans
      (mul_le_mul_of_nonneg_left (ih _ fun u hu => hs u (List.mem_cons_of_mem _ hu))
        (Real.exp_pos _).le)

theorem evolved_bound (hk : 1 ≤ k) (ht : 0 ≤ t) (hs : ∀ s ∈ r, t * noisePrice k ≤ s/4) :
    moment k (scales k) t H (evolve β n (schedule k r)) ≤ Real.exp (logBill k n H r) *
      moment k (scales k) t (roots k n H r) (wilson (unit (periods n (schedule k r))) β) :=
  (moment_mono _ _ (dominates β H r k ht)).trans (marked_bound β H r hk ht hs)


omit [∀ i, NeZero (n i)] in
theorem spread_box (k d : ℕ) {x y : Box n} (hy : y ∈ box d x) :
    anchor k n y ∈ box ((2*k+1)*d) (anchor k n x) := by
  obtain ⟨z,hz,he⟩ := mem_box.mp hy
  refine mem_box.mpr ⟨fun i => (↑(2*k+1:ℕ) : ℤ)*z i,?_,?_⟩
  · intro i
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (hz i) (Nat.cast_nonneg _)
  · intro i
    simp [anchor,he i,scale]

omit [∀ i, NeZero (n i)] in
theorem enclose (k d : ℕ) {D : Finset (Box n)} (h : H ⊆ D.biUnion (box d)) :
    parents k H ⊆ (D.image (anchor k n)).biUnion (box ((2*k+1)*d + patchRadius k)) := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp hx
  obtain ⟨z,hz,hyz⟩ := mem_biUnion.mp (h hy)
  exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hz,add (spread_box k d hyz) hxy⟩

omit [∀ i, NeZero (n i)] in
theorem logPrice_le : logPrice H ≤ 30 * H.card := by
  have he : (Excess.rim H).card ≤ 5 * H.card := by
    refine (card_union_le _ _).trans ?_
    have hh := card_biUnion_le_card_mul (univ : Finset Axis)
      (fun i => H.image fun x => x+unit n i) H.card (fun _ _ => card_image_le)
    rw [card_univ,show Fintype.card Axis = 4 from rfl] at hh
    omega
  have ht : ((tollLinks H).card:ℝ) ≤ 20 * H.card := by
    rw [tollLinks,card_product,card_univ,show Fintype.card Axis = 4 from rfl]
    exact_mod_cast (show (Excess.rim H).card * 4 ≤ 20 * H.card by omega)
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  unfold logPrice
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (tollLinks H).card), ht]

private theorem geometry {a d b c N x y : ℝ}
    (hd : 0 ≤ d) (hb : 1 ≤ b) (ha : 3 ≤ a)
    (hN : 0 ≤ N)
    (hy : y ≤ 30*d*N) (hx : x ≤ (b-1)*c) (ht : c ≤ a^4*d*N) :
    y+x ≤ (a^4*b-1)*d*N := by
  have hu : 31 ≤ a^4 := by
    exact le_trans (by norm_num : (31:ℝ) ≤ 3^4) (pow_le_pow_left₀ (by norm_num) ha _)
  linarith only [hy,hx,mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_right hu (mul_nonneg hd hN)]

omit [∀ i, NeZero (n i)] in
theorem ancestor_cost (hk : 1 ≤ k) {D : Finset (Box n)} {d : ℕ} (h : H ⊆ D.biUnion (box d)) :
    let b := ((2*(k:ℝ)+1)^4)^r.length
    ((roots k n H r).card:ℝ) ≤ b * (2*(d:ℝ)+12)^4 * D.card ∧
    logBill k n H r ≤ (b-1) * (2*(d:ℝ)+12)^4 * D.card := by
  induction r generalizing n d with
  | nil =>
    have hh := (card_le_card h).trans (card_biUnion_le_card_mul D (box d)
      ((2*d+1)^4) (fun _ _ => card _ _))
    simp only [roots,logBill,List.length_nil,pow_zero,one_mul,sub_self,zero_mul,le_refl,and_true]
    rw [mul_comm]
    exact_mod_cast hh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 2*d+1 ≤ 2*d+12) _))
  | cons s r ih =>
    let e := (2*k+1)*d+patchRadius k
    have hh := (card_le_card h).trans (card_biUnion_le_card_mul D (box d)
      ((2*d+1)^4) (fun _ _ => card _ _))
    have hc : (H.card:ℝ) ≤ (2*(d:ℝ)+12)^4 * D.card := by
      rw [mul_comm]
      exact_mod_cast hh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 2*d+1 ≤ 2*d+12) _))
    have he : 2*(e:ℝ)+12 ≤ (2*(k:ℝ)+1)*(2*d+12) := by
      unfold e patchRadius
      push_cast
      linarith only [show (1:ℝ) ≤ k by exact_mod_cast hk]
    have ha : 3 ≤ 2*(k:ℝ)+1 := by linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]
    have ht : (2*(e:ℝ)+12)^4 * (D.image (anchor k n)).card ≤
        (2*(k:ℝ)+1)^4 * (2*(d:ℝ)+12)^4 * D.card := by
      rw [← mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) he 4)
        (Nat.cast_le.mpr card_image_le) (by positivity) (by positivity)
    obtain ⟨h₁,h₂⟩ := ih _ (enclose H k d h)
    rw [mul_assoc] at h₂
    simp only [roots,logBill,List.length_cons]
    rw [pow_succ' _ r.length]
    have hb : (1:ℝ) ≤ ((2*(k:ℝ)+1)^4)^r.length :=
      one_le_pow₀ (one_le_pow₀ (by linarith only [ha]))
    constructor
    · refine h₁.trans ?_
      rw [mul_assoc,mul_assoc]
      exact (mul_le_mul_of_nonneg_left ht (by positivity :
        0 ≤ ((2*(k:ℝ)+1)^4)^r.length)).trans_eq (by ring)
    · exact geometry (by positivity) hb ha (by positivity)
        ((logPrice_le H).trans (mul_le_mul_of_nonneg_left hc (by norm_num) |>.trans_eq
          (mul_assoc _ _ _).symm)) h₂ ht


omit [∀ i, NeZero (n i)] in
theorem cost_bound (hk : 1 ≤ k) :
    let b := ((2*(k:ℝ)+1)^4)^r.length
    ((roots k n H r).card:ℝ) ≤ b * 12^4 * H.card ∧
    logBill k n H r ≤ (b-1) * 12^4 * H.card := by
  simpa using ancestor_cost H r hk (D := H) (d := 0)
    (fun x hx => mem_biUnion.mpr ⟨x,hx,center _ _⟩)

end Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange
