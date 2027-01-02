import Mettapedia.QuantumTheory.YangMills.BinaryFlux
import Mettapedia.QuantumTheory.YangMills.TwistDichotomy

/-!
# Summing a shared twist

The two transfers need not act on the same row space. Equality of
their temporal characters is enforced by summing the common seam.
In each remaining spatial sector this gives a direct sum of products
of nonnegative trace spectra. The factor one eighth is essential.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.TransferSectors.Moments

theorem mul {A B : ℕ → ℝ} (h : Moments A) (k : Moments B) :
    Moments (fun q => A q * B q) := by
  obtain ⟨I,X,hX,sX⟩ := h
  obtain ⟨J,Y,hY,sY⟩ := k
  refine ⟨I × J,fun i => X i.1 * Y i.2,fun _ => mul_nonneg (hX _) (hY _),fun q hq => ?_⟩
  simp only [mul_pow]
  have h := (sX q hq).mul (sY q hq) ((sX q hq).summable.mul_of_nonneg (sY q hq).summable
    (fun _ => pow_nonneg (hX _) _) (fun _ => pow_nonneg (hY _) _))
  exact h

theorem add {A B : ℕ → ℝ} (h : Moments A) (k : Moments B) :
    Moments (fun q => A q + B q) := by
  obtain ⟨I,X,hX,sX⟩ := h
  obtain ⟨J,Y,hY,sY⟩ := k
  refine ⟨I ⊕ J,Sum.elim X Y,?_,fun q hq => ?_⟩
  · rintro (i | j)
    · exact hX _
    · exact hY _
  · exact HasSum.sum (sX q hq) (sY q hq)

theorem finite {I : Type} (s : Finset I) {A : I → ℕ → ℝ} (h : ∀ i, Moments (A i)) :
    Moments (fun q => ∑ i ∈ s, A i q) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Empty, fun _ => 0, fun _ => le_rfl, ?_⟩
    intro q _
    simp
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

end Mettapedia.QuantumTheory.YangMills.TransferSectors.Moments

namespace Mettapedia.QuantumTheory.YangMills.TwistDichotomy

open TwistPlanes (Magnetic Electric Label join temporal spatial orient electric_card)
open TransferSectors (Sector Moments)
open BinaryFlux (chi chi_add chi_abs chi_comm)
open CenteredConnectors (Axis)
open SU2PurityTest (Size)

def coefficient (Z : ℕ → Electric → ℝ) (χ : Electric → ℝ) (q : ℕ) :=
  (∑ g, χ g * Z q g) / Fintype.card Electric

def mode (Z : ℕ → Electric → ℝ) (k : Electric) := coefficient Z (chi k)

theorem recover (Z : ℕ → Electric → ℝ) (q : ℕ) (g : Electric) :
    ∑ k, chi k g * mode Z k q = Z q g := by
  simp only [mode,coefficient,← mul_div_assoc,← sum_div,chi_comm _ g]
  change BinaryFlux.hat (BinaryFlux.hat (Z q)) g / (Fintype.card Electric : ℝ) = _
  rw [BinaryFlux.invert,mul_div_cancel_left₀ _ (by positivity)]

theorem recover_zero (Z : ℕ → Electric → ℝ) (q : ℕ) :
    ∑ k, mode Z k q = Z q 0 := by simpa using recover Z q 0

theorem fold {Z : ℕ → Electric → ℝ} (h : ∀ k, Moments (mode Z k)) (g : Electric) :
    2 * Z 2 0 ≤ Z 1 0 ^ 2 + Z 1 g ^ 2 := by
  let s := univ.filter (fun k : Electric => chi k g = 1)
  let t := univ.filter (fun k : Electric => chi k g ≠ 1)
  have he (q : ℕ) :
      ∑ k ∈ s, mode Z k q + ∑ k ∈ t, mode Z k q = Z q 0 :=
    (sum_filter_add_sum_filter_not _ _ _).trans (recover_zero _ _)
  have hu : ∑ k ∈ s, mode Z k 1 - ∑ k ∈ t, mode Z k 1 = Z 1 g := by
    refine Eq.trans ?_ (recover Z 1 g)
    rw [← sum_filter_add_sum_filter_not (s := univ) (p := fun k : Electric => chi k g = 1)
      (f := fun k => chi k g * mode Z k 1)]
    rw [sub_eq_add_neg, ← sum_neg_distrib]
    refine congrArg₂ (· + ·) (sum_congr rfl fun k hk => ?_) (sum_congr rfl fun k hk => ?_)
    · rw [(mem_filter.mp hk).2,one_mul]
    · have hneg : chi k g = -1 := (abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp
        (chi_abs _ _)).resolve_left (mem_filter.mp hk).2
      rw [hneg,neg_one_mul]
  have hs := (Moments.finite s h).power_le (n := 2) (by decide)
  have ht := (Moments.finite t h).power_le (n := 2) (by decide)
  rw [← he 2, ← he 1, ← hu]
  linarith

theorem system_of_spectrum {W : Boxes} (hp : ∀ x, 0 < W x 0)
    (hn : ∀ x w, 0 ≤ W x w)
    (h : ∀ i x m χ, (∀ a b, χ (a+b) = χ a * χ b) → χ 0 = 1 →
      Moments (coefficient (ray W i x m) χ)) : System W := by
  refine ⟨hp,?_⟩
  intro i x m
  have hm (y : Size) (k) : Moments (mode (ray W i y m) k) :=
    h i y m (chi k) (chi_add k) (BinaryFlux.chi_zero k)
  refine {
    positive := fun _ _ => hn _ _
    upper := ?_
    periodic := ?_
    invariant := ?_
    spectrum := h i x m
    fold := fold (hm x) }
  · intro q g
    rw [← recover (ray W i x m) q g, ← recover_zero (ray W i x m) q]
    apply sum_le_sum
    intro k _
    have hl : 0 ≤ mode (ray W i x m) k q := by
      simpa only [mode,coefficient,ray,stretch_one] using
        (hm (stretch i x q) k).nonneg (n := 1) (by decide)
    exact mul_le_of_le_one_left hl ((le_abs_self _).trans_eq (chi_abs _ _))
  · simpa only [recover_zero] using Moments.finite univ (hm x)
  · have he : TransferSectors.neutral (ray W i x m) = mode (ray W i x m) 0 := by
      funext q
      simp only [mode,coefficient,BinaryFlux.zero_chi,one_mul,TransferSectors.neutral]
    exact he.symm ▸ hm x 0

def share (A B : Boxes) : Boxes := fun x g => (∑ w, A x w * B x (w+g)) / 8

theorem join_add (i : Axis) (m g a b) :
    join i (m,g) + join i (a,b) = join i (m+a,g+b) := by
  funext p
  obtain ⟨y,rfl⟩ := (orient i).surjective p
  cases y <;> simp [temporal,spatial]

theorem share_ray (A B : Boxes) (i : Axis) (x : Size) (m : Magnetic) (q : ℕ)
    (g : Electric) :
    ray (share A B) i x m q g =
      (∑ a, ∑ b, ray A i x a q b * ray B i x (a+m) q (b+g)) / 8 := by
  unfold ray share
  rw [← Equiv.sum_comp (join i),Fintype.sum_prod_type]
  simp only [join_add]

theorem shifted_sum (χ : Electric → ℝ) (hc : ∀ a b, χ (a+b) = χ a * χ b)
    (F G : Electric → ℝ) :
    ∑ y, χ y * ∑ z, F z * G (z+y) =
      (∑ z, χ z * F z) * ∑ g, χ g * G g := by
  rw [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← Equiv.sum_comp (Equiv.addLeft z) (fun y => χ y * (F z * G (z+y)))]
  simp only [Equiv.coe_addLeft,hc,← add_assoc,BinaryFlux.dup,zero_add]
  apply sum_congr rfl
  intros
  ring

theorem share_coeff (A B : Boxes) (i : Axis) (x : Size) (m : Magnetic)
    (χ : Electric → ℝ) (hc : ∀ a b, χ (a+b) = χ a * χ b) (q : ℕ) :
    coefficient (ray (share A B) i x m) χ q =
      ∑ a, coefficient (ray A i x a) χ q * coefficient (ray B i x (a+m)) χ q := by
  simp only [coefficient,electric_card,Nat.cast_ofNat,share_ray,← mul_div_assoc,← sum_div]
  conv_lhs =>
    enter [1,1]
    arg 2
    ext g
    rw [mul_sum]
  rw [sum_comm, sum_div, sum_div, sum_div]
  apply sum_congr rfl
  intro a _
  rw [shifted_sum χ hc]
  ring

theorem System.share {A B : Boxes} (ha : System A) (hb : System B) :
    System (TwistDichotomy.share A B) := by
  refine system_of_spectrum ?_ ?_ ?_
  · intro x
    exact div_pos (sum_pos' (fun w _ => mul_nonneg (ha.nonneg x w) (hb.nonneg x _))
      ⟨0,mem_univ _, by simpa using mul_pos (ha.pos x) (hb.pos x)⟩) (by norm_num)
  · intro x w
    exact div_nonneg (sum_nonneg fun _ _ => mul_nonneg (ha.nonneg x _) (hb.nonneg x _))
      (by norm_num)
  · intro i x m χ hc h0
    have hu (a : Magnetic) :
        Moments (fun q => coefficient (ray A i x a) χ q *
          coefficient (ray B i x (a+m)) χ q) :=
      ((ha.sector i x a).spectrum χ hc h0).mul ((hb.sector i x (a+m)).spectrum χ hc h0)
    rw [funext (share_coeff A B i x m χ hc)]
    exact Moments.finite univ hu

open SU2PurityTest (dbl twice commute all_double cube)
open TransferDefect

theorem System.axial_step {W : Boxes} (h : System W) (i : Axis) (x : Size) :
    0 ≤ axial dbl (Real.log ∘ periodic W) i x ∧
    (axial dbl (Real.log ∘ periodic W) i x ≤ 1/10 →
      axial dbl (Real.log ∘ periodic W) i (dbl i x) ≤
        16/25 * (axial dbl (Real.log ∘ periodic W) i x)^2) := by
  obtain ⟨ι,w,hp,hs⟩ := (h.sector i x 0).periodic
  have he : stretch i x 4 = dbl i (dbl i x) := by
    unfold stretch dbl
    rw [Function.update_self,Function.update_idem]
    congr 1
    apply Subtype.ext
    change (x i : ℕ) * 4 - 1 + 1 = ((x i : ℕ)*2)*2
    rw [mul_assoc]
    exact Nat.sub_add_cancel (Nat.mul_pos (x i).2 (by decide : 0 < 4))
  have ha := hs 1 (by decide)
  have hb := hs 2 (by decide)
  have hc := hs 4 (by decide)
  simp only [ray,he,stretch_one,stretch_two,TwistPlanes.trivial,pow_one] at ha hb hc
  refine CompactTransferGap.CompactSpectral.trace_defect w hp ha hb ?_ (h.pos x) (h.pos _)
  simp only [← pow_mul]
  exact hc

/-- A single small defect forces small defects on arbitrarily large
dyadic copies of the same cube. -/
theorem System.decay {W : Boxes} (h : System W) (t : ℕ+)
    (ht : delta (periodic W) (cube t) ≤ 1/100) (k : ℕ) :
    90 * delta (periodic W) (cube (t*2^k)) ≤ (9/10)^(2^k) := by
  have he (j : ℕ) : (double dbl)^[j] (cube t) = cube (t*2^j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, all_double,pow_succ,← mul_assoc]
      rfl
  have hd (x : Size) : defect dbl (Real.log ∘ periodic W) x = delta (periodic W) x := by
    rw [defect,all_double]
    rfl
  have hu := iterate dbl (Real.log ∘ periodic W) commute h.axial_step (cube t)
    ((hd _).trans_le ht) k
  rw [he,hd] at hu
  exact hu

end Mettapedia.QuantumTheory.YangMills.TwistDichotomy
