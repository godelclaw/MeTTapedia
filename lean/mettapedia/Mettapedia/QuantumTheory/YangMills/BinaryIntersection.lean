import Mettapedia.QuantumTheory.YangMills.BinaryTorus

/-!
# Intersection of binary fluxes on a periodic box

Take the opposite plaquette orientation at the reflected site. Pulling
a difference across this pairing gives the forward difference again.
Consequently all terms involving a link curl vanish and only the six
intersections of complementary stacks remain.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.BinaryTorus

open BinaryFlux (Bits twice inner inner_add inner_comm)
open TwistPlanes (Bit Label)
open CenteredConnectors SU2CenteredBlock
open StrongCouplingCrossing (Plane)

abbrev p01 : Plane 4 := ⟨(0,1), by decide⟩
abbrev p02 : Plane 4 := ⟨(0,2), by decide⟩
abbrev p03 : Plane 4 := ⟨(0,3), by decide⟩
abbrev p12 : Plane 4 := ⟨(1,2), by decide⟩
abbrev p13 : Plane 4 := ⟨(1,3), by decide⟩
abbrev p23 : Plane 4 := ⟨(2,3), by decide⟩

def other (p : Plane 4) : Plane 4 :=
  if p = p01 then p23 else if p = p02 then p13 else if p = p03 then p12 else
    if p = p12 then p03 else if p = p13 then p02 else p01

theorem six (f : Plane 4 → Bit) :
    ∑ p, f p = f p01 + f p02 + f p03 + f p12 + f p13 + f p23 := by
  rw [show (univ : Finset (Plane 4)) = {p01,p02,p03,p12,p13,p23} by decide]
  simp [p01,p02,p03,p12,p13,p23]
  abel

theorem other_twice : ∀ p : Plane 4, other (other p) = p := by decide

theorem separate : ∀ p : Plane 4, p.1.1 ≠ (other p).1.1 ∧ p.1.1 ≠ (other p).1.2 ∧
    p.1.2 ≠ (other p).1.1 ∧ p.1.2 ≠ (other p).1.2 := by decide

theorem covers : ∀ (p : Plane 4) (i : Axis),
    i = p.1.1 ∨ i = p.1.2 ∨ i = (other p).1.1 ∨ i = (other p).1.2 := by decide

def pair : Equiv.Perm (Plane 4) := ⟨other,other,other_twice,other_twice⟩

def transpose : Label →+ Label where
  toFun w := w ∘ other
  map_zero' := rfl
  map_add' _ _ := rfl

variable {X : Type} [AddCommGroup X] (e : Axis → X)

def mirror : Equiv.Perm (Plane 4 × X) := pair.prodCongr (Equiv.neg _)

def star : Plaquettes X →+ Plaquettes X where
  toFun U := U ∘ mirror
  map_zero' := rfl
  map_add' _ _ := rfl

theorem star_apply (U : Plaquettes X) (p : Plane 4) (x : X) :
    star U (p,x) = U (other p,-x) := rfl

theorem star_star (U : Plaquettes X) : star (star U) = U := by
  funext ⟨p,x⟩
  rw [star_apply,star_apply,other_twice,neg_neg]

def diff (i : Axis) (f : X → Bit) (x : X) := f x + f (x+e i)

theorem interchange (i j : Axis) (f : X → Bit) :
    diff e i (diff e j f) = diff e j (diff e i f) := by
  funext x
  simp only [diff,add_right_comm x (e i) (e j)]
  abel

variable [Fintype X]

theorem adjoint (i : Axis) (f g : X → Bit) :
    ∑ x, diff e i f x * g (-x) = ∑ x, f x * diff e i g (-x) := by
  simp only [diff,add_mul,mul_add,sum_add_distrib]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight (e i)) _ _ fun x => ?_
  simp

theorem pairing (U V : Plaquettes X) : inner (star U) V = inner U (star V) := by
  refine Fintype.sum_equiv mirror _ _ ?_
  rintro ⟨p,x⟩
  change _ = U (other p,-x) * star V (other p,-x)
  rw [star_apply,star_apply,other_twice,neg_neg]

def term (U V : Bonds X) (i j k l : Axis) :=
  ∑ x, diff e i (fun z => U (z,j)) x * diff e k (fun z => V (z,l)) (-x)

theorem change (U V : Bonds X) (i j k l : Axis) :
    term e U V i j k l = term e U V k j i l := by
  unfold term
  rw [adjoint,adjoint e k,interchange]

theorem expand (U V : Bonds X) (i j k l : Axis) :
    ∑ x, curl e U x i j * curl e V (-x) k l =
      term e U V i j k l + term e U V j i k l +
        term e U V i j l k + term e U V j i l k := by
  simp only [term,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold diff curl
  ring


theorem exact (U V : Bonds X) :
    inner (boundary e U) (star (boundary e V)) = 0 := by
  rw [BinaryFlux.inner,Fintype.sum_prod_type,six]
  change (∑ x, curl e U x 0 1 * curl e V (-x) 2 3) +
    (∑ x, curl e U x 0 2 * curl e V (-x) 1 3) +
    (∑ x, curl e U x 0 3 * curl e V (-x) 1 2) +
    (∑ x, curl e U x 1 2 * curl e V (-x) 0 3) +
    (∑ x, curl e U x 1 3 * curl e V (-x) 0 2) +
    (∑ x, curl e U x 2 3 * curl e V (-x) 0 1) = 0
  simp only [expand]
  rw [change e U V 2 0 1 3,
    change e U V 3 0 1 2,
    change e U V 3 0 2 1,
    change e U V 1 2 0 3,
    change e U V 2 1 0 3,
    change e U V 1 3 0 2,
    change e U V 3 1 0 2,
    change e U V 3 1 2 0,
    change e U V 2 3 0 1,
    change e U V 3 2 0 1,
    change e U V 2 3 1 0,
    change e U V 3 2 1 0]
  abel_nf
  have hh (z : Bit) : (2 : ℤ) • z = 0 := by revert z; decide
  simp only [hh,zero_add]

variable (n : Axis → ℕ)

def located (p : Plane 4) (x : Box n) := x p.1.1 = 0 ∧ x p.1.2 = 0

def stack : Label →+ Plaquettes (Box n) where
  toFun w px := if located n px.1 px.2 then w px.1 else 0
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp only [Pi.add_apply]; split <;> simp

theorem stack_apply (u : Label) (p : Plane 4) (x : Box n) :
    stack n u (p,x) = if located n p x then u p else 0 := rfl

theorem stack_shift (u : Label) (p : Plane 4) (i : Axis)
    (hi : i ≠ (other p).1.1) (hj : i ≠ (other p).1.2) (x : Box n) :
    diff (unit n) i (fun y => stack n u (other p,y)) x = 0 := by
  have h : stack n u (other p,x + unit n i) = stack n u (other p,x) := by
    rw [stack_apply,stack_apply]
    apply if_congr _ rfl rfl
    simp [located,unit,Ne.symm hi,Ne.symm hj]
  rw [diff,h,twice]

variable [∀ i, NeZero (n i)]

theorem closed (U : Bonds (Box n)) (v : Label) :
    inner (boundary (unit n) U) (star (stack n v)) = 0 := by
  rw [BinaryFlux.inner,Fintype.sum_prod_type]
  refine sum_eq_zero fun p _ => ?_
  have h (x : Box n) : boundary (unit n) U (p,x) =
      diff (unit n) p.1.1 (fun z => U (z,p.1.2)) x +
      diff (unit n) p.1.2 (fun z => U (z,p.1.1)) x := by
    change curl _ _ _ _ _ = _
    unfold curl diff
    abel
  simp only [h,star_apply,add_mul,sum_add_distrib]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := separate p
  let g (x) := stack n v (other p,x)
  rw [adjoint _ _ _ g,adjoint _ _ _ g]
  simp only [g,stack_shift n v p _ h₁ h₂,stack_shift n v p _ h₃ h₄,mul_zero,
    sum_const_zero,add_zero]

theorem complementary (u v : Label) :
    inner (stack n u) (star (stack n (transpose v))) = inner u v := by
  rw [BinaryFlux.inner,Fintype.sum_prod_type,BinaryFlux.inner]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_eq_single 0]
  · have hh : transpose v (other p) = v p := congrArg v (other_twice p)
    simp [star_apply,stack_apply,hh,located]
  · intro x _ hx
    by_cases h : located n p x
    · have h' : ¬ located n (other p) (-x) := by
        intro he
        simp only [located,Pi.neg_apply,neg_eq_zero] at he
        apply hx
        funext i
        rcases covers p i with rfl|rfl|rfl|rfl
        · exact h.1
        · exact h.2
        · exact he.1
        · exact he.2
      simp [star_apply,stack_apply,h']
    · simp [stack_apply,h]
  · simp


def includeImage : Image n →+ Plaquettes (Box n) := (boundary (unit n)).range.subtype

def dualImage : Image n →+ Plaquettes (Box n) := star.comp (includeImage n)

def dualStack : Label →+ Plaquettes (Box n) := star.comp ((stack n).comp transpose)

theorem cross (a : Label) (U : Bonds (Box n)) (b : Label) (V : Bonds (Box n)) :
    inner (stack n a + boundary (unit n) U)
      (star (stack n (transpose b) + boundary (unit n) V)) = inner a b := by
  have he : inner (stack n a) (star (boundary (unit n) V)) = 0 := by
    rw [BinaryFlux.inner_comm,pairing,closed]
  rw [map_add,inner_add,BinaryFlux.inner_comm (_+_),inner_add,
    BinaryFlux.inner_comm _ (stack n a),BinaryFlux.inner_comm _ (boundary (unit n) U),
    complementary,closed]
  rw [BinaryFlux.inner_comm (_ + _),inner_add,
    BinaryFlux.inner_comm _ (stack n a),BinaryFlux.inner_comm _ (boundary (unit n) U),
    he,exact]
  simp

/-- Duality on every rectangle, without any parity restriction. -/
theorem dual_box : BinaryFlux.Paired (includeImage n) (dualImage n) (stack n) (dualStack n) where
  left := by intro x y he; exact Subtype.ext he
  right := by
    intro x y he
    change star x.val = star y.val at he
    have hu := congrArg (fun z => star z) he
    rw [star_star, star_star] at hu
    exact Subtype.ext hu
  size := count n
  cross a x b y := by
    obtain ⟨U,hu⟩ := x.property
    obtain ⟨V,hv⟩ := y.property
    change inner (stack n a + x.val) (star (stack n (transpose b)) + star y.val) = _
    rw [← hu,← hv,← map_add]
    exact cross n a U b V

open BinaryFlux (part mass hat swap)

def B (u : ℝ) (w : Label) := part (includeImage n) u (stack n w)

theorem dual_mass (u : ℝ) (U : Plaquettes (Box n)) : mass u (star U) = mass u U :=
  Equiv.prod_comp mirror (fun x => BinaryFlux.wt u (U x))

theorem dual_B (u : ℝ) (w : Label) :
    part (dualImage n) u (dualStack n w) = B n u (transpose w) := by
  refine sum_congr rfl fun x _ => ?_
  change mass u (star (stack n (transpose w)) + star x.val) =
    mass u (stack n (transpose w) + x.val)
  rw [← map_add,dual_mass]

theorem duality {u : ℝ} (hu : 0 ≤ u) (w : Label) :
    hat (B n u) w * B n (swap u) 0 =
      hat (B n u) 0 * B n (swap u) (transpose w) := by
  have he := (dual_box n).normalized hu w
  rw [← map_zero (dualStack n),dual_B,dual_B,map_zero] at he
  exact he


theorem trans_trans (w : Label) : transpose (transpose w) = w :=
  funext fun p => congrArg w (other_twice p)

def dualLabels : Equiv.Perm Label := ⟨transpose,transpose,trans_trans,trans_trans⟩

theorem label_card : Fintype.card Label = 64 := by
  simp [Label,plane_card,Bit,ZMod.card]

theorem B_pos {u : ℝ} (hu : 0 ≤ u) : 0 < B n u 0 := by
  rw [B,map_zero]; exact BinaryFlux.part_pos _ hu

theorem B_ge {u : ℝ} (hu : 0 ≤ u) (w : Label) : 0 ≤ B n u w :=
  BinaryFlux.part_ge _ _ hu

theorem ratio_product {u : ℝ} (hu : 0 ≤ u) :
    (∑ w, B n u w) * (∑ w, B n (swap u) w) =
      64 * B n u 0 * B n (swap u) 0 := by
  have he := BinaryFlux.invert (B n u) 0
  have hh : ∑ w, hat (B n u) w = 64 * B n u 0 := by
    simpa only [hat,BinaryFlux.zero_chi,one_mul,label_card,Nat.cast_ofNat] using he
  rw [← hh,sum_mul (f := hat (B n u))]
  have hr : ∑ w, B n (swap u) w = ∑ w, B n (swap u) (transpose w) :=
    (Equiv.sum_comp dualLabels (B n (swap u))).symm
  rw [hr,mul_sum]
  apply sum_congr rfl
  intro w _
  simpa only [hat,BinaryFlux.zero_chi,one_mul] using (duality n hu w).symm

/-- At the self-dual activity the projected partition equals the
ordinary one on every box. No thermodynamic limit is taken. -/
theorem self_dual {u : ℝ} (hu : 0 ≤ u) (he : swap u = u) :
    ∑ w, B n u w = 8 * B n u 0 := by
  have hh := ratio_product n hu
  rw [he] at hh
  have hp := B_pos n hu
  have hl := sum_nonneg (s := univ) (fun w _ => B_ge n hu w)
  nlinarith

theorem compare {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) (hv : v ≤ 1) (a b : Label) :
    B n u a * B n v b ≤ B n u 0 * B n v (a+b) := by
  simp only [B,map_zero,map_add]
  exact BinaryFlux.compare _ hu h hv _ _

def critical := Real.sqrt 2 - 1

theorem critical_pos : 0 < critical := by
  unfold critical
  nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem critical_lt : critical < 1 := by
  unfold critical
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem fixed : swap critical = critical := by
  have hh : 1+critical ≠ 0 := by have := critical_pos; positivity
  rw [swap,div_eq_iff hh]
  unfold critical
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem critical_trace : ∑ w, B n critical w = 8 * B n critical 0 :=
  self_dual n critical_pos.le fixed

end Mettapedia.QuantumTheory.YangMills.BinaryTorus
