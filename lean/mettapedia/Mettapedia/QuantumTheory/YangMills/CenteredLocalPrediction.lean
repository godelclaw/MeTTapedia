import Mettapedia.QuantumTheory.YangMills.WilsonLocalPrediction
import Mettapedia.QuantumTheory.YangMills.CenteredWilsonPosterior

/-!
# Local prediction along centered SU(2) histories

The input can already be the output of an arbitrary prefix. The
comparison hypothesis tests the posterior on each actual generated
prior. Periodic geometry, the loss from the size of the enlarged
support, the invariant radius and transport through the schedule are
then explicit.
-/

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Prediction

open CenteredConnectors Exterior
open WilsonEliminationRoutes
open Mettapedia.GSLT.Ultrainfinite
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box cell_box)
open Mettapedia.Combinatorics.PolymerGas

variable {n : Axis → ℕ} {k R : ℕ}

def around (A : Finset (Box n)) (R : ℕ) := A.biUnion (box R)

theorem around_card (A : Finset (Box n)) :
    #(around A R) ≤ #A * (2*R+1)^4 := by
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s := A) (fun x _ => CoverBox.card R x)

variable [∀ i, NeZero (n i)]

/-- Division with the same offset in every cell works also at a seam. -/
theorem buffer (hk : 1 ≤ k) (hR : 12 ≤ R) (A : Finset (Box (dilate k n))) :
    around ((around A (2*R)).image (parent k n)) ((R+3)/4) ⊆
      around (A.image (parent k n)) R := by
  intro z hz
  obtain ⟨w,hw,hzw⟩ := mem_biUnion.mp hz
  obtain ⟨y,hya,rfl⟩ := mem_image.mp hw
  obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hya
  refine mem_biUnion.mpr ⟨_,mem_image_of_mem (parent k n) hx,?_⟩
  let u := R - (R+3)/4
  have hr : 2*R ≤ (2*k+1)*u := by
    exact le_trans (show 2*R ≤ 3*u by unfold u; omega)
      (Nat.mul_le_mul_right u (by omega))
  have hm : parent k n y ∈ box u (parent k n x) :=
    cell_box _ (CoverBox.mono hr x hy)
  exact CoverBox.mono (show u+(R+3)/4 ≤ R by unfold u; omega) _ (CoverBox.add hm hzw)

abbrev law (β : ℝ) (n : Axis → ℕ) [∀ i, NeZero (n i)] (p : Schedule) :=
  WilsonKernelTransport.state volume (evolve β n p) (evolve_pos β n p)

def same (A : Finset (Box n)) (U V : Config n) : Prop :=
  ∀ l, l.1 ∈ A → U l = V l

variable (β : ℝ)

def edge (k : ℕ) (s : ℝ) (n : Axis → ℕ) [∀ i, NeZero (n i)] (p : Schedule) :
    Step (law β (dilate k n) p) (law β n ((k,s)::p)) :=
  WilsonKernelTransport.step volume volume ((rectangle k n).kernel s)
    (evolve β (dilate k n) p) (evolve_pos β (dilate k n) p)

/-- The first part of the schedule in list order is applied last. -/
def chain (p : Schedule) : (n : Axis → ℕ) → [∀ i, NeZero (n i)] → (q : Schedule) →
    Route Step (law β (periods n q) p) (law β n (q++p))
  | _, _, [] => .refl _
  | n, _, (k,s)::q => (chain p (dilate k n) q).append
    (.cons (edge β k s n (q++p)) (.refl _))

/-- Unnormalized transport of a marked density through the remaining
schedule. The mark may have either sign. -/
def integrate : (n : Axis → ℕ) → [∀ i, NeZero (n i)] → (q : Schedule) →
    C(Config (periods n q),ℝ) → C(Config n,ℝ)
  | _, _, [], F => F
  | n, _, (k,s)::q, F => (rectangle k n).output s (integrate (dilate k n) q F)

theorem weighted_chain (p q : Schedule) (F : C(Config (periods n q),ℝ)) :
    evolve β n (q ++ p) * WilsonEliminationRoutes.action (chain β p n q) F =
      integrate n q (evolve β (periods n q) p * F) := by
  induction q generalizing n with
  | nil => rfl
  | cons t q ih =>
    rcases t with ⟨k,s⟩
    rw [chain]
    erw [action_append]
    let G := WilsonEliminationRoutes.action (chain β p (dilate k n) q) F
    have hu := weighted_project (k := k) (n := n) s (evolve β (dilate k n) (q ++ p))
      G (evolve_pos β (dilate k n) (q ++ p))
    exact hu.trans (congrArg ((rectangle k n).output s) (ih F))

/-- Spatial approximation of a posterior mean at one generated measure.
The approximant only uses the projected support and its buffer. -/
def Comparison (K P σ : ℝ) (k : ℕ) (s : ℝ) (n : Axis → ℕ)
    [∀ i, NeZero (n i)] (p : Schedule) : Prop :=
  ∀ (A : Finset (Box (dilate k n))) (L : ℕ),
    ∀ H : C(Config (dilate k n),ℝ), (∀ x, |H x| ≤ 1) →
      (∀ U V, same A U V → H U = H V) →
      ∃ G : C(Config n,ℝ), (∀ V, |G V| ≤ 1) ∧
        (∀ U V, same (around (A.image (parent k n)) L) U V → G U = G V) ∧
        meanAbs (law β n ((k,s)::p)) ((edge β k s n p).project H - G) ≤
        #A * K * Real.exp (-σ*(L-P))

def comparisons (K P σ : ℝ) (p : Schedule) :
    (n : Axis → ℕ) → [∀ i, NeZero (n i)] → Schedule → Prop
  | _, _, [] => True
  | n, _, (k,s)::q => 1 ≤ k ∧ Comparison β K P σ k s n (q++p) ∧
    comparisons K P σ p (dilate k n) q

def window (p : Schedule) (A : Finset (Box n)) : Windows (law β n p) :=
  fun R => same (around A R)

variable {β : ℝ} {K P σ ξ s N : ℝ} {r : ℕ} {p : Schedule}

theorem Comparison.control (h : Comparison β K P σ k s n p) (hk : 1 ≤ k)
    (hK : 0 ≤ K) (hσ : 0 ≤ σ) (hr : 12 ≤ r) (A : Finset (Box (dilate k n)))
    (ha : (#A : ℝ) ≤ N) :
    ExteriorBound (.cons (edge β k s n p) (.refl _)) (window β p A)
      (window β ((k,s)::p) (A.image (parent k n))) r
      (fun R => N * (4^4*K * (1+R:ℝ)^4 * Real.exp (-σ*(R/4-P)))) := by
  intro R hR H hH hloc
  obtain ⟨G,hG,hread,ht⟩ := h (around A (2*R)) ((R+3)/4) H hH hloc
  refine ⟨G,hG,fun U V he => hread U V (fun l hl =>
    he l (buffer hk (hr.trans hR) A hl)),?_⟩
  apply ht.trans
  have hc : (#(around A (2*R)) : ℝ) ≤ N * (4 * (1+R:ℝ))^4 := by
    refine le_trans (b := (#A:ℝ) * (2*(2*R:ℝ)+1)^4)
      (by exact_mod_cast around_card (R := 2*R) A) ?_
    have hn : 0 ≤ N := (Nat.cast_nonneg _).trans ha
    exact mul_le_mul ha (pow_le_pow_left₀ (by positivity) (by linarith) 4) (by positivity) hn
  have hl : (R:ℝ) ≤ 4 * (↑((R+3)/4) : ℝ) := by
    exact_mod_cast (show R ≤ 4 * ((R+3)/4) by omega)
  calc
    _ ≤ N * (4 * (1+R:ℝ))^4 * K * Real.exp (-σ*(R/4-P)) := by
      have hn : 0 ≤ N := (Nat.cast_nonneg _).trans ha
      apply mul_le_mul (mul_le_mul_of_nonneg_right hc hK) _ (Real.exp_pos _).le (by positivity)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr hσ))
    _ = _ := by ring

/-- A controlled history can begin at a generated density. The site
charge is paid once per initial site, independently of the depth. -/
theorem propagate {q : Schedule} (h : comparisons β K P σ p n q) (hK : 0 ≤ K)
    (hξ : 0 < ξ) (hσ : 16*ξ ≤ σ) (hr : 12 ≤ r)
    (hl : 4^4*K * (1+2/ξ)^4 * Real.exp (σ*P) ≤ Real.exp (ξ*r))
    (hq : Real.exp (-ξ*r) ≤ 1/2)
    (A : Finset (Box (periods n q))) (F : C(Config (periods n q),ℝ))
    (ha : (#A : ℝ) ≤ N)
    (hf : Predictable (window β p A) ξ r (2*N*Real.exp (-ξ*r)) F) :
    Predictable (window β (q++p) (A.image (tip n q))) ξ r
      (2*N*Real.exp (-ξ*r)) (WilsonEliminationRoutes.action (chain β p n q) F) := by
  induction q generalizing n with
  | nil =>
    have he : A.image (tip n []) = A := image_id
    rw [he]
    exact hf
  | cons t q ih =>
    rcases t with ⟨k,s⟩
    obtain ⟨hk,he,ht⟩ := h
    let B := A.image (tip (dilate k n) q)
    have hc : (#B:ℝ) ≤ N := (show (#B:ℝ) ≤ #A by exact_mod_cast card_image_le).trans ha
    have hi := ih ht A F ha hf
    have hw : A.image (tip n ((k,s)::q)) = B.image (parent k n) := by
      exact (Finset.image_image (s := (A : Finset (Box (periods (dilate k n) q))))
        (f := tip (dilate k n) q) (g := parent k n)).symm
    rw [hw, chain]
    erw [action_append]
    exact hi.invariant _ (by positivity) ((Nat.cast_nonneg _).trans ha) hξ hσ hl hq
      (he.control hk hK (by linarith) hr B hc)

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Prediction
