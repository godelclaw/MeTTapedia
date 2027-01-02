import Mettapedia.Analysis.VanishingJet
import Mettapedia.QuantumTheory.YangMills.WilsonExceptionalEntry
import Mettapedia.QuantumTheory.YangMills.WilsonAffineExtraction

/-!
# Fourth-order contact and the regular Wilson remainder

Keep the fourth power of the imaginary curvature with the low-degree
terms. The difference from the exact contact is a polynomial in the
Wilson potential, beginning with its cube. Its order of vanishing
and its size at positive radius follow from the same product estimate.
-/

noncomputable section
set_option autoImplicit false
open scoped Quaternion ContDiff Classical
open Finset

namespace Mettapedia.QuantumTheory.YangMills.WilsonQuarticEntry

open SU2WilsonBlockPilot (SU2)
open Mettapedia.Analysis SU2WilsonCoordinates SU2WilsonJets
open SU2WilsonBlockIntegration (potential)
open SU2WilsonBlockIntegration.Thermal (potential_eq)
open WilsonCurvatureChart
open StrongCouplingCrossing (Plane holonomy)

def quartic (u : SU2) := ‖vector u‖^4/8

def tail (u : SU2) := potential u ^ 2 / 2 - quartic u

theorem formula (u : SU2) :
    tail u = (1/2:ℝ) • (potential u ^ 3) + (-1/8:ℝ) • (potential u ^ 4) := by
  rw [tail,quartic,show ‖vector u‖^4 = (‖vector u‖^2)^2 by ring,norm_vector_sq,
    potential_eq,smul_eq_mul,smul_eq_mul]
  ring

variable {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → SU2} {t L : ℝ}

theorem wilson_jet (ht : 0 ≤ t) (ht' : t ≤ 1) (hl : 0 ≤ L)
    (hu : JetBoundAt (fun y => quaternion (U y)) 0 L)
    (h : ‖quaternion (U 0) - 1‖ ≤ t) :
    VanishingJet t (2*L) 2 (fun y => potential (U y)) 0 := by
  have he : VanishingJet t L 1 (fun y => quaternion (U y) - 1) 0 := by
    refine ⟨hu.1.sub contDiff_const,fun k => ?_⟩
    cases k with
    | zero => simpa [norm_iteratedFDeriv_zero] using h
    | succ k =>
      have hh : ContDiff ℝ (k+1 : ℕ) (fun y => quaternion (U y)) := hu.1.of_le (by simp)
      have hc : ContDiff ℝ (k+1 : ℕ) (fun _ : E => (1:ℍ)) := contDiff_const
      have hfun : (fun y => quaternion (U y) - 1) =
          ((fun y => quaternion (U y)) - (fun _ : E => (1:ℍ))) := rfl
      rw [hfun]
      rw [iteratedFDeriv_sub_apply hh.contDiffAt hc.contDiffAt,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k),Pi.zero_apply,sub_zero,
        Nat.sub_eq_zero_of_le (by omega : 1 ≤ k+1),pow_zero,mul_one]
      exact hu.2 _
  have hh := (he.norm_sq ht ht' hl).contract (a := 1/2) (by norm_num)
  simpa only [smul_eq_mul,norm_quaternion_sub_one_sq,← mul_assoc,
    show (1/2:ℝ)*2=1 by norm_num,one_mul] using hh

theorem tail_jet (ht : 0 ≤ t) (ht' : t ≤ 1) (hl : 0 ≤ L)
    (hu : JetBoundAt (fun y => quaternion (U y)) 0 L)
    (h : ‖quaternion (U 0) - 1‖ ≤ t) :
    VanishingJet t (8*L) 6 (fun y => tail (U y)) 0 := by
  have he := wilson_jet ht ht' hl hu h
  have h3 := (he.pow ht ht' (by positivity) 3).mono ht ht' (by positivity)
    (show (↑(3:ℕ):ℝ)*(2*L) ≤ 8*L by norm_num; linarith) (by decide : 6 ≤ 3*2)
  have h4 := (he.pow ht ht' (by positivity) 4).mono ht ht' (by positivity)
    (show (↑(4:ℕ):ℝ)*(2*L) ≤ 8*L by norm_num; linarith) (by decide : 6 ≤ 4*2)
  simp_rw [formula]
  exact h3.combo h4 (by norm_num)

theorem rotated_jet (V : α → SU2) (ls : List (α → E →L[ℝ] Vector))
    (e : Fin 4 → α) (ht : 0 ≤ t) (ht' : t ≤ 1) (hl : 0 ≤ L)
    (h : ‖quaternion (holonomy (V ∘ e)) - 1‖ ≤ t)
    (hr : ∀ i B, B ∈ ls → ‖B (e i)‖ ≤ L) :
    VanishingJet t (8*(4*(ls.length*L))) 6
      (fun x => tail (holonomy (rotate V ls x ∘ e))) 0 :=
  tail_jet ht ht' (by positivity)
    (jet_holonomy (rotate V ls) e (by positivity)
      (fun i => jet_rotate V ls hl _ (hr i))) (by simpa)

theorem rotated_bound (V : α → SU2) (ls : List (α → E →L[ℝ] Vector))
    (e : Fin 4 → α) (ht : 0 ≤ t) (ht' : t ≤ 1) (hs : ls.length ≤ 5)
    (h : ‖quaternion (holonomy (V ∘ e)) - 1‖ ≤ t)
    (hr : ∀ i B, B ∈ ls → ‖B (e i)‖ ≤ 4*t) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun x => tail (holonomy (rotate V ls x ∘ e))) 0‖ ≤
      640^k*t^6 := by
  have hh : (ls.length:ℝ) ≤ 5 := by exact_mod_cast hs
  have hu := (rotated_jet V ls e ht ht' (by positivity) h hr).mono ht ht' (by positivity)
    (show 8*(4*(ls.length*(4*t))) ≤ 640*t by nlinarith) le_rfl
  exact hu.scaled ht ht' (by norm_num) k

theorem at_origin (ls : List (α → E →L[ℝ] Vector)) (e : Fin 4 → α)
    : ContDiff ℝ ω (fun x => tail (holonomy (rotate 1 ls x ∘ e))) ∧
      ∀ k : ℕ, k ≤ 5 → iteratedFDeriv ℝ k (fun x => tail (holonomy (rotate 1 ls x ∘ e))) 0 = 0 := by
  let L : ℝ := ∑ B ∈ ls.toFinset, ∑ i : Fin 4, ‖B (e i)‖
  have hh (i : Fin 4) (B) (hb : B ∈ ls) : ‖B (e i)‖ ≤ L := by
    have h₁ := single_le_sum (f := fun j => ‖B (e j)‖) (fun _ _ => norm_nonneg _) (mem_univ i)
    have h₂ := single_le_sum (f := fun C : α → E →L[ℝ] Vector => ∑ j : Fin 4, ‖C (e j)‖)
      (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (List.mem_toFinset.mpr hb)
    exact h₁.trans h₂
  have hh' := rotated_jet 1 ls e le_rfl zero_le_one (by unfold L; positivity)
    (by simp [holonomy]) hh
  exact ⟨hh'.1,fun k hk => hh'.zero (by omega)⟩

open WilsonExceptionalEntry
open CenteredConnectors (Axis)
open CenteredWords (Field)
open SU2CenteredBlock (Box unit wilson)
open Mettapedia.Combinatorics.PolymerGas CoverBox

variable {n : Axis → ℕ} [∀ i, NeZero (n i)]

def reads (i : Index n) : Fin 4 → Box n × Axis :=
  ![(i.2,i.1.1.1),(i.2+unit n i.1.1.1,i.1.1.2),
    (i.2+unit n i.1.1.2,i.1.1.1),(i.2,i.1.1.2)]

def plaquette (i : Index n) (U : Field (Box n) SU2) := holonomy (U ∘ reads i)

omit [∀ i, NeZero (n i)] in
theorem value (i : Index n) (U : Field (Box n) SU2) : values U i = potential (plaquette i U) := rfl

variable (q : Rule n)

def retained (U : Field (Box n) SU2) (i : Index n) :=
  if q.regular (values U) i then (1-q.direct) * quartic (plaquette i U) else 0

def regularTerm (β : ℝ) (i : Index n) (U : Field (Box n) SU2) :=
  (β*(1-q.direct)) • tail (plaquette i U)

def included (β : ℝ) (U : Field (Box n) SU2) (i : Index n) :=
  if q.regular (values U) i then regularTerm q β i U else 0

/-- Exact Wilson density with the quartic curvature in the low-order
part, the residual in the regular logarithm and the original exceptional
activities unchanged. -/
theorem reconstruct (β : ℝ) (U : Field (Box n) SU2) :
    wilson (unit n) β U =
    Real.exp (-β * ∑ i, (q.base (values U) i + retained q U i) - ∑ i, included q β U i) *
    ∑ Γ ∈ (stencil n q.r).covers (q.flags (values U)),
      ∏ C ∈ Γ, ∑ R ∈ C.powerset, q.K β U C R := by
  rw [q.reconstruct]
  congr 2
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold Rule.contact retained included regularTerm tail
  by_cases h : q.regular (values U) i <;> simp only [h,↓reduceIte,smul_eq_mul,← value] <;> ring

omit [∀ i, NeZero (n i)] in
theorem regular_chord (i : Index n) (U : Field (Box n) SU2) {t : ℝ}
    (ht : 0 ≤ t) (he : q.h ≤ t^2/2) (h : q.regular (values U) i) :
    ‖quaternion (plaquette i U)-1‖ ≤ t := by
  have hh := h i (by simp)
  rw [value] at hh
  nlinarith [norm_quaternion_sub_one_sq (plaquette i U)]

omit [∀ i, NeZero (n i)] in
theorem regular_bound (i : Index n) {β t : ℝ} (hb : 0 ≤ β) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (he : q.h ≤ t^2/2)
    (U : Field (Box n) SU2) (h : q.regular (values U) i)
    (ls : List (Box n × Axis → E →L[ℝ] Vector)) (hs : ls.length ≤ 5)
    (hr : ∀ j B, B ∈ ls → ‖B (reads i j)‖ ≤ 4*t)
    (k : ℕ) :
    ‖iteratedFDeriv ℝ k (regularTerm q β i ∘ rotate U ls) 0‖ ≤ β * (640^k*t^6) := by
  have hc := regular_chord q i U ht he h
  have hh := (rotated_jet U ls (reads i) ht ht' (by positivity) hc hr).1
  have hd := rotated_bound U ls (reads i) ht ht' hs hc hr k
  change ‖iteratedFDeriv ℝ k ((β*(1-q.direct)) •
    (fun x => tail (holonomy (rotate U ls x ∘ reads i)))) 0‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hh.of_le (by simp : (k : ℕ∞ω) ≤ ω)).contDiffAt,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hb (sub_nonneg.mpr q.direct_le))]
  exact mul_le_mul (mul_le_of_le_one_right hb (by linarith [q.direct_pos])) hd (norm_nonneg _) hb

omit [∀ i, NeZero (n i)] in
theorem regular_vanishes (i : Index n) (β : ℝ)
    (ls : List (Box n × Axis → E →L[ℝ] Vector)) {k : ℕ} (hk : k ≤ 5) :
    iteratedFDeriv ℝ k (regularTerm q β i ∘ rotate 1 ls) 0 = 0 := by
  obtain ⟨hh,hz⟩ := at_origin ls (reads i)
  change iteratedFDeriv ℝ k ((β*(1-q.direct)) •
    (fun x => tail (holonomy (rotate 1 ls x ∘ reads i)))) 0 = 0
  rw [iteratedFDeriv_const_smul_apply (hh.of_le (by simp : (k : ℕ∞ω) ≤ ω)).contDiffAt,
    hz k hk,smul_zero]

theorem regular_cover {s : ℕ} (hs : 1 ≤ s) (x : Box n) :
    coverSize (box s) (box 1 x) ≤ 1 := by
  have hu : {x} ∈ connectedPlaquettes (box s) := by
    simp only [connectedPlaquettes,mem_filter,mem_univ,true_and]
    rw [coe_singleton]
    exact SimpleGraph.Connected.of_subsingleton
  exact (coverSize_le _ hu (by simpa using CoverBox.mono hs x)).trans_eq (card_singleton _)

/-- The test field, word chart and order can be chosen separately
at each of the six face labels before summing. The good-domain
predicate is held fixed during differentiation. -/
theorem spatial {s : ℕ} (hs : 1 ≤ s) (x : Box n) {a β t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ β) (ht : 0 ≤ t) (ht' : t ≤ 1) (he : q.h ≤ t^2/2)
    (U : Plane 4 → Field (Box n) SU2)
    (h : ∀ p, q.regular (values (U p)) (p,x))
    (ls : Plane 4 → List (Box n × Axis → E →L[ℝ] Vector))
    (hl : ∀ p, (ls p).length ≤ 5)
    (hr : ∀ p j B, B ∈ ls p → ‖B (reads (p,x) j)‖ ≤ 4*t)
    (k : Plane 4 → ℕ) (hk : ∀ p, k p ≤ 5) :
    ∑ p : Plane 4, Real.exp (a * coverSize (box s) (box 1 x)) *
      ‖iteratedFDeriv ℝ (k p) (regularTerm q β (p,x) ∘ rotate (U p) (ls p)) 0‖ ≤
      6 * Real.exp a * β * (640^5 * t^6) := by
  have hw : Real.exp (a * coverSize (box s) (box 1 x)) ≤ Real.exp a :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right ha (by exact_mod_cast regular_cover hs x))
  have hh (p) := (regular_bound q (p,x) hb ht ht' he (U p) (h p) (ls p) (hl p)
    (hr p) (k p)).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 640) (hk p)) (by positivity)) hb)
  refine (sum_le_sum (fun p _ => mul_le_mul hw (hh p) (norm_nonneg _) (Real.exp_pos _).le)).trans_eq ?_
  rw [sum_const,card_univ,show Fintype.card (Plane 4) = 6 by decide,nsmul_eq_mul]
  push_cast
  ring

open Real (exp_le_exp exp_pos)

/-- One common onset for the regular and exceptional entry bounds.
Here g = Real.exp (1-u), beta = g⁻² and the chord threshold is g times u^P. -/
theorem onset {P : ℕ} (hp : 2 ≤ P) {a u : ℝ} (ha : 0 ≤ a)
    (hu : 2*(12*(P:ℝ))^2 + 2*(a+54) ≤ u) :
    let β := Real.exp (2*(u-1))
    let g := Real.exp (1-u)
    let t := g*u^P
    12 ≤ u ∧ a ≤ u^2 ∧ 0 < t ∧ t ≤ 1 ∧ u^4/2 ≤ β*(t^2/2) ∧
      6 * Real.exp a * β * (640^5 * t^6) ≤ g^3 := by
  intro β g t
  have hh : 12 ≤ u := by linarith [sq_nonneg (12*(P:ℝ))]
  have h1 : 1 ≤ u := by linarith
  have h2 : (2:ℝ) ≤ P := by exact_mod_cast hp
  have hP : (0:ℝ) < P := by linarith
  have h0 : 0 < u := by linarith
  have hv : u ≤ Real.exp (u / (12*P)) := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (u/(12*P)) (by positivity) 2)
    norm_num
    field_simp
    nlinarith
  have hv' : u^P ≤ Real.exp (u/12) := by
    refine (pow_le_pow_left₀ h0.le hv P).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1; field_simp
  have ht : t ≤ Real.exp (1-u+u/12) := by
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left hv' (exp_pos _).le
  have he : β*g^2 = 1 := by
    unfold β g
    rw [← Real.exp_nat_mul,← Real.exp_add]
    push_cast
    ring_nf
    exact Real.exp_zero
  have hc : (6:ℝ)*640^5 ≤ Real.exp 53 := by
    have hz : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hz 53
    rw [← Real.exp_nat_mul] at hb
    norm_num at hb
    exact le_trans (by norm_num) hb
  refine ⟨hh,by nlinarith,by unfold t g; positivity,ht.trans ?_,?_,?_⟩
  · rw [Real.exp_le_one_iff]
    linarith
  · unfold t
    rw [mul_pow,← mul_div_assoc,← mul_assoc,he,one_mul,← pow_mul]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ h1 (by omega)) (by norm_num)
  · calc
      _ = 6*640^5 * Real.exp a * β * t^6 := by ring
      _ ≤ Real.exp 53 * Real.exp a * β * Real.exp (1-u+u/12)^6 := by
        have hβ : 0 < β := exp_pos _
        have hn : 0 ≤ t := by unfold t g; positivity
        gcongr
      _ ≤ _ := by
        unfold β g
        rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,
          ← Real.exp_add,exp_le_exp]
        push_cast
        linarith [sq_nonneg (12*(P:ℝ))]


/-- Simultaneous entry on arbitrary rectangular periods. The axes,
face indices and inverse convention are those of the centered Wilson
density. The site sum uses the regular Taylor test and the hit sum
uses the full exceptional activity envelope, including exemptions. -/
theorem entry {P : ℕ} (hp : 2 ≤ P) {a u : ℝ} (ha : 0 ≤ a)
    (hu : 2*(12*(P:ℝ))^2 + 2*(a+54) ≤ u)
    (hr : q.r ≤ u^2) (he : q.h = (Real.exp (1-u)*u^P)^2/2)
    {s : ℕ} (hs : radius q.r ≤ s) (x : Box n) :
    let β := Real.exp (2*(u-1))
    let g := Real.exp (1-u)
    let t := g*u^P
    (∀ U : Plane 4 → Field (Box n) SU2, (∀ p, q.regular (values (U p)) (p,x)) →
      ∀ ls : Plane 4 → List (Box n × Axis → E →L[ℝ] Vector), (∀ p, (ls p).length ≤ 5) →
      (∀ p j B, B ∈ ls p → ‖B (reads (p,x) j)‖ ≤ 4*t) →
      ∀ k : Plane 4 → ℕ, (∀ p, k p ≤ 5) →
        ∑ p : Plane 4, Real.exp (a * coverSize (box s) (box 1 x)) *
          ‖iteratedFDeriv ℝ (k p) (regularTerm q β (p,x) ∘ rotate (U p) (ls p)) 0‖ ≤ g^3) ∧
    ∑ C ∈ (connectedPlaquettes (stencil n q.r).scope).filter
          (fun C => x ∈ support q.r C),
      ∑ R ∈ C.powerset, Real.exp (a*coverSize (box s) (support q.r C) + β*q.H/2*R.card) *
        q.peak β C R ≤ Real.exp (-(u^2)) := by
  intro β g t
  obtain ⟨hl,ha',ht,ht',hc,hg⟩ := onset hp ha hu
  have hb : 0 ≤ β := (Real.exp_pos _).le
  constructor
  · intro U h ls hls hm k hk
    have hs' : 1 ≤ s := (Nat.le_add_left _ _).trans hs
    exact (spatial q hs' x ha hb ht.le ht' he.le U h ls hls hm k hk).trans hg
  · exact q.entry hl hr ha ha' hb (by rw [he]; exact hc) x hs

end Mettapedia.QuantumTheory.YangMills.WilsonQuarticEntry
