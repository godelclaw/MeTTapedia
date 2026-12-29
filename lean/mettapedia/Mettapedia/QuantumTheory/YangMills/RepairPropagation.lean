import Mettapedia.QuantumTheory.YangMills.CenteredGaugeHistory
import Mettapedia.QuantumTheory.YangMills.RepairHistory
import Mettapedia.QuantumTheory.YangMills.CenteredTileMoments
import Mettapedia.QuantumTheory.YangMills.CenteredWilsonEnvelope

/-!
# Conditional probabilities of large curvature after repair

Propagate an exponential majorant through a group of normalized centered
steps. At the initial layer average over all positive repair branches.
Use a union of inverse patches and charge its energy once. This allows
overlapping tests and requires no independence of the output defects.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange

open CenteredConnectors CenteredWords SU2CenteredBlock
open SU2WilsonBlockPilot (SU2)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)

/-- The last precision is the first entry. The result is a continuous
function of the given initial links. -/
def response (k : ℕ) : (n : Axis → ℕ) → [∀ i, NeZero (n i)] → (r : List ℝ) →
    C(Field (Box n) SU2,ℝ) → C(Field (Box (periods n (schedule k r))) SU2,ℝ)
  | _, _, [], F => F
  | n, _, s::r, F => response k (dilate k n) r ((rectangle k n).forward s F)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k : ℕ}
    (H : Finset (Box n)) {s t c : ℝ} (F : C(Field (Box n) SU2,ℝ))

theorem forward_majorant (hk : 1 ≤ k) (ht : 0 ≤ t) (hs : t * noisePrice k ≤ s/4)
    (hF : ∀ V, F V ≤ Real.exp (c + t * budget k (scales k) V H))
    (U : Field (Box (dilate k n)) SU2) :
    (rectangle k n).forward s F U ≤
      Real.exp (c + logPrice H + t * budget k (scales k) U (parents k H)) := by
  let B := rectangle k n
  let f := fun V => Real.exp (t * budget k (scales k) V H)
  have hc : Continuous f := by unfold f; fun_prop
  have hd : Continuous (fun V => B.density s (V,U)) :=
    (B.density s).continuous.comp (continuous_id.prodMk continuous_const)
  have hsp : 0 ≤ s := by linarith only [hs,mul_nonneg ht (price_pos k).le]
  have hi := conditional_source (scales k) (scales k) H U (parents k H) hk (scales_small k)
    (follows_self _) (scales_radius hk) (parents_include k H) hsp ht hs
  have hp := (credit_bounds (scales k) U (parents k H) k 4).1
  change (∫ V, B.density s (V,U) * F V) ≤ _
  calc
    _ ≤ ∫ V, Real.exp c * (f V * B.density s (V,U)) := by
      refine integral_mono (integrable_continuous_fun _ (hd.mul F.continuous))
        (integrable_continuous_fun _ (continuous_const.mul (hc.mul hd))) ?_
      intro V
      have hh := hF V
      rw [Real.exp_add] at hh
      dsimp only
      rw [mul_comm,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hh (B.density_pos _ _).le
    _ ≤ _ := by
      rw [integral_const_mul, add_assoc, Real.exp_add c]
      refine mul_le_mul_of_nonneg_left (hi.trans (Real.exp_le_exp.mpr ?_)) (Real.exp_pos _).le
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_self _ hp) ht)

theorem response_majorant (hk : 1 ≤ k) (ht : 0 ≤ t) (r : List ℝ)
    (hs : ∀ s ∈ r, t * noisePrice k ≤ s/4)
    (hF : ∀ V, F V ≤ Real.exp (c + t * budget k (scales k) V H))
    (U : Field (Box (periods n (schedule k r))) SU2) :
    response k n r F U ≤ Real.exp (c + logBill k n H r +
      t * budget k (scales k) U (roots k n H r)) := by
  induction r generalizing n c with
  | nil =>
    rw [response,logBill,roots,add_zero]
    exact hF U
  | cons s r ih =>
    rw [response,logBill,roots,← add_assoc]
    exact ih _ _ (fun u hu => hs u (List.mem_cons_of_mem _ hu))
      (forward_majorant H F hk ht (hs s List.mem_cons_self) hF) U

end Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Test

open CenteredConnectors CenteredWords SU2CenteredBlock CenteredTileBound
open CenteredTileBound.Exchange
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)
open Mettapedia.Combinatorics.PolymerGas

variable {T : Test} {m R r k : ℕ} {n : Axis → ℕ} [∀ i, NeZero (n i)]
    {A : Box n → Bool} {U : Field (Box n) SU2}

/-- A deterministic family of large vertices with quiet annuli.
They are chosen before drawing the activation pattern. -/
def Isolated (T : Test) (U : Field (Box n) SU2) (I : Finset (Box n)) : Prop :=
  ∀ x ∈ I, T.θ ≤ peak U x ∧ ∀ z ∈ T.shell x, peak U z ≤ T.ε/2

theorem isolated_energy (rank : Box n ↪ ℕ) (hp : T.prob U A ≠ 0)
    (hr : T.inner ≤ R) (hm : R < m) (hw : 2*m ≤ T.outer) (hn : ∀ i, 2*m < n i)
    (hsize : T.inner + r + 2 ≤ m)
    {I P : Finset (Box n)} (hI : T.Isolated U I) (hs : P ⊆ I.biUnion (box r)) :
    faces (replaceAt m R (T.chosen rank A) U) P 2 ≤
      #I * (shellCostSq m * T.ε^2) := by
  let W := replaceAt m R (T.chosen rank A) U
  let c := 4 * (treeCost m * T.ε)
  have he (y) (hy : y ∈ P) (i j) : front W y i j ≤ c := by
    obtain ⟨x,hx,hxy⟩ := mem_biUnion.mp (hs hy)
    obtain ⟨o,ho,hxo⟩ := representative rank hp (forced hp (hI x hx).1 (hI x hx).2)
    exact small_front (selected_control hp ho hr hm hw hn)
      hsize (CoverBox.add (CoverBox.symm hxo) hxy) i j
  have hc : (#P : ℝ) ≤ #I * (2*(m:ℝ)+1)^4 := by
    have hh := (card_le_card hs).trans (card_biUnion_le_card_mul I (box r) ((2*r+1)^4)
      (fun x _ => CoverBox.card _ _))
    exact_mod_cast hh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  calc
    _ ≤ ∑ _i : Axis, ∑ _j : Axis, ∑ _x ∈ P, c^2 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun x hx =>
        pow_le_pow_left₀ (front_nn _ _ _ _) (he x hx i j) _
    _ = 16 * (#P : ℝ) * c^2 := by
      simp only [sum_const,nsmul_eq_mul,card_univ, Fintype.card_fin]
      norm_num [Axis]
      ring
    _ ≤ 16 * (#I * (2*(m:ℝ)+1)^4) * c^2 := by gcongr
    _ = _ := by unfold shellCostSq c; ring

/-- Conditional integral starting with the original field. For a
nonempty precision list the first prediction uses the repaired field
and every later prediction uses the preceding draw. -/
def average (T : Test) (m R k : ℕ) (n : Axis → ℕ) [∀ i, NeZero (n i)] (a : List ℝ)
    (rank : Box (periods n (schedule k a)) ↪ ℕ)
    (U : Field (Box (periods n (schedule k a))) SU2) (F : C(Field (Box n) SU2,ℝ)) :=
  ∑ A, T.prob U A * response k n a F (replaceAt m R (T.chosen rank A) U)

theorem conditional_bound (a : List ℝ) (H : Finset (Box n))
    (rank : Box (periods n (schedule k a)) ↪ ℕ)
    (U : Field (Box (periods n (schedule k a))) SU2)
    (hr : T.inner ≤ R) (hm : R < m) (hw : 2*m ≤ T.outer)
    (hn : ∀ i, 2*m < periods n (schedule k a) i) (hsize : T.inner+r+2 ≤ m)
    {I : Finset (Box (periods n (schedule k a)))} (hI : T.Isolated U I)
    (hs : roots k n H a ⊆ I.biUnion (box r))
    (hk : 1 ≤ k) {t c : ℝ} (ht : 0 ≤ t) (ha : ∀ s ∈ a, t * noisePrice k ≤ s/4)
    (F : C(Field (Box n) SU2,ℝ))
    (hF : ∀ V, F V ≤ Real.exp (c + t * budget k (scales k) V H)) :
    T.average m R k n a rank U F ≤
      Real.exp (c + logBill k n H a + t * (#I * (shellCostSq m * T.ε^2))) := by
  let D := Real.exp (c + logBill k n H a + t * (#I * (shellCostSq m * T.ε^2)))
  have he : ∑ A, T.prob U A * D = D := by rw [← sum_mul,T.total,one_mul]
  refine le_trans ?_ he.le
  refine sum_le_sum fun A _ => ?_
  by_cases hp : T.prob U A = 0
  · simp [hp]
  refine mul_le_mul_of_nonneg_left ?_ (T.prob_nonneg U A)
  refine (response_majorant H F hk ht a ha hF _).trans (Real.exp_le_exp.mpr ?_)
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ ht)
  exact (budget_upper (scales k) _ _ k).trans (isolated_energy rank hp hr hm hw hn hsize hI hs)


/-- Continuous test majorizing the indicator of at least one large
plaquette at every prescribed base, with arbitrary plane at each. -/
def majorant (k : ℕ) (H : Finset (Box n)) (θ t : ℝ) : C(Field (Box n) SU2,ℝ) :=
  ⟨fun V => Real.exp (-(t * ratio (scales k) * θ^2 * #H) +
                        t * ratio (scales k) * faces V H 2), by unfold faces; fun_prop⟩

omit [∀ i, NeZero (n i)] in
theorem majorant_ge_one (k : ℕ) (H : Finset (Box n)) {θ t : ℝ} (hθ : 0 ≤ θ)
    (ht : 0 ≤ t) (V : Field (Box n) SU2) (hv : ∀ x ∈ H, ∃ i j, θ ≤ front V x i j) :
    1 ≤ majorant k H θ t V := by
  have he : θ^2 * #H ≤ faces V H 2 := by
    rw [faces,reorder,mul_comm,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    obtain ⟨i,j,h⟩ := hv x hx
    refine (pow_le_pow_left₀ hθ h _).trans ?_
    refine (single_le_sum (f := fun b => (front V x i b)^2)
      (fun _ _ => sq_nonneg _) (mem_univ j)).trans ?_
    exact single_le_sum (f := fun a => ∑ b, (front V x a b)^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
  apply Real.one_le_exp
  rw [neg_add_eq_sub, sub_nonneg, mul_assoc (t * _)]
  exact mul_le_mul_of_nonneg_left he (mul_nonneg ht (scales_ratio k).le)

def bill (k d j : ℕ) := (((2*(k:ℝ)+1)^4)^j-1) * (2*(d:ℝ)+12)^4

/-- Exponential suppression in the number of specified output bases.
No separation assumption is made on those bases. The cutoff on the
precision uses the length of this group and the terminal test radius. -/
theorem joint_tail (a : List ℝ) (H : Finset (Box n))
    (rank : Box (periods n (schedule k a)) ↪ ℕ)
    (U : Field (Box (periods n (schedule k a))) SU2)
    (hr : T.inner ≤ R) (hm : R < m) (hw : 2*m ≤ T.outer)
    (hn : ∀ i, 2*m < periods n (schedule k a) i) (hsize : T.inner+r+2 ≤ m)
    {I : Finset (Box (periods n (schedule k a)))} (hI : T.Isolated U I)
    (hs : roots k n H a ⊆ I.biUnion (box r)) (hi : I.card ≤ H.card)
    (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) (ha : ∀ s ∈ a, t * noisePrice k ≤ s/4)
    {D : Finset (Box n)} {d : ℕ} (hD : H ⊆ D.biUnion (box d)) (hcard : D.card ≤ H.card)
    (hcut : 2 * shellCostSq m * T.ε^2 ≤ ratio (scales k) * T.θ^2)
    (hon : 4 * bill k d a.length ≤ t * ratio (scales k) * T.θ^2) :
    T.average m R k n a rank U (majorant k H T.θ t) ≤
      Real.exp (-(t * ratio (scales k) * T.θ^2 * #H) / 4) := by
  have hf (V : Field (Box n) SU2) :
      majorant k H T.θ t V ≤ Real.exp (-(t * ratio (scales k) * T.θ^2 * #H) +
          t * budget k (scales k) V H) := by
    apply Real.exp_le_exp.mpr
    rw [mul_assoc t (ratio (scales k)) (faces _ _ _)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (budget_lower (scales k) _ _ (scales_one k) k) ht)
  refine (conditional_bound a H rank U hr hm hw hn hsize hI hs hk ht ha _ hf).trans
    (Real.exp_le_exp.mpr ?_)
  have hb : logBill k n H a ≤ bill k d a.length * #D := (ancestor_cost H a hk hD).2
  have hp := mul_nonneg (mul_nonneg ht (scales_ratio k).le) (sq_nonneg T.θ)
  have he := mul_le_mul_of_nonneg_right hon (Nat.cast_nonneg (α := ℝ) D.card)
  have he' := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hcard) hp
  have hi' := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hi) hp
  have hh := mul_le_mul_of_nonneg_left hcut
    (mul_nonneg ht (Nat.cast_nonneg (α := ℝ) I.card))
  linarith only [hb,he,he',hi',hh]

open GaugeAverage (rootsOf)

omit [∀ i, NeZero (n i)] in
theorem roots_enclosed (hk : 1 ≤ k) (a : List ℝ) (H D : Finset (Box n))
    (d : ℕ) (hD : H ⊆ D.biUnion (box d)) :
    roots k n H a ⊆ (D.image (rootsOf n (schedule k a))).biUnion
      (box ((2*k+1)^a.length * (d+6))) := by
  induction a generalizing n d with
  | nil =>
    intro x hx
    obtain ⟨z,hz,hxz⟩ := mem_biUnion.mp (hD hx)
    refine mem_biUnion.mpr ⟨_,mem_image_of_mem _ hz,?_⟩
    exact CoverBox.mono (by simp) _ hxz
  | cons s a ih =>
    have he := ih _ _ _ (enclose H k d hD)
    have hh : (2*k+1)*d + patchRadius k + 6 ≤ (2*k+1)*(d+6) := by
      unfold patchRadius
      rw [mul_add (2*k+1) d]
      omega
    intro x hx
    rw [roots] at hx
    obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp (he hx)
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    refine mem_biUnion.mpr ⟨_,mem_image_of_mem _ hp,?_⟩
    rw [List.length_cons,pow_succ,mul_assoc]
    exact CoverBox.mono (Nat.mul_le_mul_left _ hh) _ hxy

/-- A geometric criterion stated entirely at the two ends of the group.
A preassigned large input vertex may serve several output bases. -/
theorem local_tail (a : List ℝ) (H : Finset (Box n))
    (rank : Box (periods n (schedule k a)) ↪ ℕ)
    (U : Field (Box (periods n (schedule k a))) SU2)
    (hr : T.inner ≤ R) (hm : R < m) (hw : 2*m ≤ T.outer)
    (hn : ∀ i, 2*m < periods n (schedule k a) i)
    (hsize : T.inner + (r + (2*k+1)^a.length * 6) + 2 ≤ m)
    (f : Box n → Box (periods n (schedule k a)))
    (hf : ∀ x ∈ H, f x ∈ box r (rootsOf n (schedule k a) x))
    (hI : T.Isolated U (H.image f))
    (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) (ha : ∀ s ∈ a, t * noisePrice k ≤ s/4)
    (hcut : 2 * shellCostSq m * T.ε^2 ≤ ratio (scales k) * T.θ^2)
    (hon : 4 * bill k 0 a.length ≤ t * ratio (scales k) * T.θ^2) :
    T.average m R k n a rank U (majorant k H T.θ t) ≤
      Real.exp (-(t * ratio (scales k) * T.θ^2 * #H) / 4) := by
  have hd : H ⊆ H.biUnion (box 0) :=
    fun x hx => mem_biUnion.mpr ⟨x,hx,CoverBox.center _ _⟩
  refine joint_tail a H rank U hr hm hw hn hsize hI ?_ card_image_le hk ht ha hd le_rfl hcut hon
  intro x hx
  obtain ⟨z,hz,hxz⟩ := mem_biUnion.mp (roots_enclosed hk a H H 0 hd hx)
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  exact mem_biUnion.mpr ⟨_,mem_image_of_mem f hy,CoverBox.add (CoverBox.symm (hf y hy)) hxz⟩

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Test
