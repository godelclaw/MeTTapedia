import Mettapedia.QuantumTheory.YangMills.CenteredTileBudget
import Mettapedia.QuantumTheory.YangMills.CenteredExcessHistory

/-!
# Uniform coercivity and accumulated savings on a centered history

The field at each step may be arbitrary. The correction and cover
radius are unchanged throughout. The price schedule is allowed to
decrease. A constant schedule with two packing scales gives a positive
coercivity constant before specifying any of the periods or the depth.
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
open Excess (Layer)

variable {k m : ℕ} {n : Axis → ℕ} [∀ i, NeZero (n i)]

def scales (k : ℕ) : Budget :=
  Budget.ofWidth ((radius k)^2/4) 2 (by positivity) le_rfl

theorem scales_small (k : ℕ) : 4*(scales k).base ≤ (radius k)^2 := by
  change 4*((radius k)^2/4) ≤ _
  linarith

theorem scales_one (k : ℕ) : (scales k).base ≤ 1 := by
  have hh := pow_le_pow_left₀ (radius_pos k).le (limits k).1 2
  linarith [scales_small k]

theorem scales_radius (hk : 1 ≤ k) : 2*4 ≤ (2*k+1)^(scales k).h := by
  have he : (scales k).h = 2 := by norm_num [scales,Budget.ofWidth]
  rw [he]
  nlinarith

theorem scales_ratio (k : ℕ) : 0 < ratio (scales k) :=
  ratio_pos (show 0 < (radius k)^2/4 by have := radius_pos k; positivity)

theorem follows_self (p : Budget) : p.Follows p := ⟨le_rfl, le_rfl, le_rfl, fun _ => le_rfl⟩

/-- N is exactly the sum of the realized squared noise on the links
of the output patch and its forward shifts. -/
inductive Transition (k : ℕ) : Layer → Layer → ℝ → Prop where
  | apply {n : Axis → ℕ} (hn : ∀ i, NeZero (n i)) (hn' : ∀ i, NeZero (dilate k n i))
      (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)
      (P : Finset (Box (dilate k n))) (H : Finset (Box n))
      (inverse : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P) :
      Transition k ⟨_,hn',U,P⟩ ⟨_,hn,V,H⟩ (patchNoise k n U V H)

def layerCost (k : ℕ) (q : Budget) (x : Layer) :=
  let := x.positive
  budget k q x.U x.sites

def gain (k l : ℕ) (q : Budget) (x : Layer) :=
  let := x.positive
  saving k l q x.U x.sites

theorem gain_nn (k l : ℕ) (q : Budget) (x : Layer) : 0 ≤ gain k l q x := by
  let := x.positive
  exact saving_nn _ _ _ _ _

theorem Transition.pay {x y : Layer} {N : ℝ} (h : Transition k x y N)
    (hk : 1 ≤ k) {q p : Budget} {l : ℕ}
    (hq : 4*q.base ≤ (radius k)^2) (hp : p.Follows q) (hl : 2*l ≤ (2*k+1)^q.h) :
    layerCost k p y + gain k l q x ≤ layerCost k q x + noisePrice k * N := by
  cases h with
  | apply hn hn' U V P H hin =>
    let := hn
    exact budget_step q p V H U P hk hq hp hl hin

variable {X : ℕ → Layer} {N : ℕ → ℝ}

theorem history (hk : 1 ≤ k) (h : ∀ j < m, Transition k (X j) (X (j+1)) (N j))
    (q : ℕ → Budget) (l : ℕ → ℕ)
    (hq : ∀ j < m, 4*(q j).base ≤ (radius k)^2)
    (hp : ∀ j < m, (q (j+1)).Follows (q j)) (hl : ∀ j < m, 2*l j ≤ (2*k+1)^(q j).h) :
    layerCost k (q m) (X m) + (∑ j ∈ range m, gain k (l j) (q j) (X j)) ≤
      layerCost k (q 0) (X 0) + noisePrice k * ∑ j ∈ range m, N j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hh := ih (fun j hj => h j (by omega)) (fun j hj => hq j (by omega))
      (fun j hj => hp j (by omega)) (fun j hj => hl j (by omega))
    have he := (h m (by omega)).pay hk (hq m (by omega)) (hp m (by omega)) (hl m (by omega))
    rw [sum_range_succ,sum_range_succ]
    linarith only [hh,he]

def squared (x : Layer) := faces x.U x.sites 2

theorem coercive (hk : 1 ≤ k) (h : ∀ j < m, Transition k (X j) (X (j+1)) (N j)) :
    ratio (scales k) * squared (X m) + (∑ j ∈ range m, gain k 4 (scales k) (X j)) ≤
    squared (X 0) + noisePrice k * ∑ j ∈ range m, N j := by
  let := (X 0).positive
  let := (X m).positive
  exact le_trans (add_le_add (budget_lower _ _ _ (scales_one k) k) le_rfl)
    ((history hk h (fun _ => scales k) (fun _ => 4) (fun _ _ => scales_small k)
      (fun _ _ => follows_self _) (fun _ _ => scales_radius hk)).trans
        (add_le_add (budget_upper _ _ _ _) le_rfl))

end Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange
