import Mettapedia.QuantumTheory.YangMills.RepairKernel
import Mettapedia.QuantumTheory.YangMills.CenteredTileHistory

/-!
# Curvature after local repair and centered integration

For an arbitrary finite history after one repair, a surviving defect
requires a witness on the original shell or a definite sum of realized
squared noise on the inverse patches. The estimate uses the nonlinear
history inequality without a smallness test on intermediate fields.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge

open CenteredConnectors CenteredWords SU2CenteredBlock CenteredTileBound
open CenteredTileBound.Exchange
open CenteredTileBound.Excess (Layer)
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas
open CoverBox (box)

variable {n : Axis → ℕ} {o x : Box n} {m R r k j : ℕ} {W : Field (Box n) SU2}
  {δ : ℝ} {S : Finset (Box n)}

theorem small_front (hc : Control gap (readBox o W) (block m) δ)
    (hr : r + 2 ≤ m) (hx : x ∈ box r o) (i j : Axis) : front W x i j ≤ δ := by
  obtain ⟨z,hz,rfl⟩ := box_eq.mp hx
  have hh {y : Site} {s : ℕ} (a : Axis) (h : y ∈ block s) : y + basis a ∈ block (s+1) := by
    refine mem_block.mpr fun b => ?_
    have := abs_le.mp (mem_block.mp h b)
    rw [add_at,abs_le]
    split <;> omega
  have h := hc z i j (block_mono (by omega) hz)
    (block_mono (by omega) (hh i hz)) (block_mono (by omega) (hh j hz))
    (block_mono hr (hh j (hh i hz)))
  rw [front,← unit_rect]
  simpa [rect,run,CenteredWords.read,delta,lengthVec,readBox,shift_step] using h

/-- Depends on the lift radius, independently of all periods. -/
def shellCostSq (m : ℕ) := 16 * (2*(m:ℝ)+1)^4 * (4 * treeCost m)^2

theorem small_box (hc : Control gap (readBox o W) (block m) (4 * (treeCost m * δ)))
    (hr : r + 2 ≤ m) (hs : S ⊆ box r o) : faces W S 2 ≤ shellCostSq m * δ^2 := by
  let c := 4 * (treeCost m * δ)
  calc
    _ ≤ ∑ _i : Axis, ∑ _j : Axis, ∑ _x ∈ S, c^2 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun x hx =>
        pow_le_pow_left₀ (front_nn _ _ _ _) (small_front hc hr (hs hx) i j) _
    _ = 16 * (#S : ℝ) * c^2 := by
      simp only [sum_const,nsmul_eq_mul,card_univ, Fintype.card_fin]
      norm_num [Axis]
      ring
    _ ≤ 16 * (2*(m:ℝ)+1)^4 * c^2 := by
      have hh := (card_le_card (hs.trans (CoverBox.mono (show r ≤ m by omega) o))).trans
        (CoverBox.card m o)
      gcongr
      exact_mod_cast hh
    _ = _ := by unfold shellCostSq c; ring

variable {X : ℕ → Layer} {N : ℕ → ℝ}

/-- The sum is over the actual squared discrepancy on the links of the
selected intermediate patches and their forward shifts. -/
theorem history_bound [∀ i, NeZero (n i)]
    (hc : Control gap (readBox o W) (block m) (4 * (treeCost m * δ)))
    (hr : r + 2 ≤ m) (hs : S ⊆ box r o)
    (hi : X 0 = ⟨n,inferInstance,W,S⟩)
    (hk : 1 ≤ k) (h : ∀ a < j, Transition k (X a) (X (a+1)) (N a)) :
    ratio (scales k) * squared (X j) ≤
      shellCostSq m * δ^2 + noisePrice k * ∑ a ∈ range j, N a := by
  have hh := coercive hk h
  have he : squared (X 0) ≤ shellCostSq m * δ^2 := by
    rw [hi]
    exact small_box hc hr hs
  have hn := sum_nonneg (s := range j) fun a _ => gain_nn k 4 (scales k) (X a)
  linarith only [he,hn,hh]


theorem squared_single (Y : Layer) {x : Box Y.n} (hx : x ∈ Y.sites) (i j : Axis) :
    (front Y.U x i j)^2 ≤ squared Y := by
  refine (single_le_sum (f := fun z => (front Y.U z i j)^2)
    (fun _ _ => sq_nonneg _) hx).trans ?_
  refine (single_le_sum (f := fun b => ∑ z ∈ Y.sites, (front Y.U z i b)^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j)).trans ?_
  exact single_le_sum (f := fun a => ∑ b, ∑ z ∈ Y.sites, (front Y.U z a b)^2)
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)

namespace Test

variable [∀ i, NeZero (n i)] {T : Test} {A : Box n → Bool} {U : Field (Box n) SU2}
  {rank : Box n ↪ ℕ}

/-- The output energy estimate holds on every inverse patch contained
in the inner part of the selected lift. -/
theorem selected_history (hp : T.prob U A ≠ 0) (ho : o ∈ T.chosen rank A)
    (hr : T.inner ≤ R) (hm : R < m) (hw : 2*m ≤ T.outer) (hn : ∀ i, 2*m < n i)
    (hsize : r + 2 ≤ m) (hs : S ⊆ box r o)
    (hi : X 0 = ⟨n,inferInstance,replaceAt m R (T.chosen rank A) U,S⟩)
    (hk : 1 ≤ k) (h : ∀ a < j, Transition k (X a) (X (a+1)) (N a)) :
    ratio (scales k) * squared (X j) ≤
      shellCostSq m * T.ε^2 + noisePrice k * ∑ a ∈ range j, N a :=
  history_bound (selected_control hp ho hr hm hw hn) hsize hs hi hk h

/-- A fixed fraction of the output threshold is required in squared
noise unless the original input has a second witness in the annulus.
The size condition allows any representative chosen within the inner
test radius. -/
theorem survival (hp : T.prob U A ≠ 0) (hx : T.θ ≤ peak U x)
    (hr : T.inner ≤ R) (hm : R < m) (hw : 2*m ≤ T.outer) (hn : ∀ i, 2*m < n i)
    (hsize : T.inner + r + 2 ≤ m) (hs : S ⊆ box r x)
    (hi : X 0 = ⟨n,inferInstance,replaceAt m R (T.chosen rank A) U,S⟩)
    (hk : 1 ≤ k) (h : ∀ a < j, Transition k (X a) (X (a+1)) (N a))
    (hcut : 2 * shellCostSq m * T.ε^2 ≤ ratio (scales k) * T.θ^2)
    {z : Box (X j).n} (hz : z ∈ (X j).sites) {a b : Axis}
    (hv : T.θ ≤ front (X j).U z a b) :
    (∃ y ∈ T.shell x, T.ε/2 < peak U y) ∨
      ratio (scales k) * T.θ^2 / (2 * noisePrice k) ≤ ∑ t ∈ range j, N t := by
  rcases repair_dichotomy rank hp hx with ⟨o,ho,ho'⟩|he
  · have hs' : S ⊆ box (T.inner+r) o :=
      fun _ hy => CoverBox.add (CoverBox.symm ho') (hs hy)
    have hq := selected_history hp ho hr hm hw hn hsize hs' hi hk h
    have hu := mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ T.θ_pos.le hv 2).trans (squared_single _ hz a b))
      (scales_ratio k).le
    right
    apply (div_le_iff₀ (mul_pos (by norm_num) (price_pos k))).mpr
    linarith only [hu,hcut,hq]
  · exact Or.inl he

end Test

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge
