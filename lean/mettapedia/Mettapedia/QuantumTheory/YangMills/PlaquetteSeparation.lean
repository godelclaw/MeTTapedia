import Mettapedia.ProbabilityTheory.GaussianImageTail
import Mettapedia.QuantumTheory.YangMills.MaxwellRank
import Mettapedia.QuantumTheory.YangMills.SU2CenteredEvolution
import Mathlib.Algebra.Order.Chebyshev

/-!
# Energy away from a pair of plaquettes

There are four elementary three-cubes through a given face and their
remaining faces are disjoint. At most one cube can meet a second marked
face. The resulting energy bound applies to Maxwell curls and to actual
Wilson holonomies. It needs no smallness condition.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PlaquetteSeparation
open CenteredConnectors CenteredWords SU2CenteredBlock MaxwellRank

abbrev Address (n : Axis → ℕ) := Box n × Axis × Axis
abbrev Wall := Option (Bool × Bool)

variable {n : Axis → ℕ}

def plane (i j : Axis) := (min i j, max i j)

private lemma plane_eq {i j k l : Axis} :
    plane i j = plane k l ↔ (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  simp only [plane, Prod.mk.injEq]
  simp only [min_def, max_def]
  split_ifs <;> grind

def leg (i j : Axis) (b : Bool) : Axis := if b then j else i

/-- The opposite face, followed by the two pairs of sides. -/
def wall (x : Box n) (i j : Axis) (a : Axis × Bool) : Wall → Address n
  | none => (x + delta (unit n) a, i, j)
  | some (s,t) =>
    (x + (if a.2 then -unit n a.1 else 0) +
      (if t then unit n (leg j i s) else 0), plane (leg i j s) a.1)

def transverse (i j : Axis) : Finset (Axis × Bool) :=
  univ.filter fun a => a.1 ≠ i ∧ a.1 ≠ j

lemma transverse_card {i j : Axis} (h : i < j) : #(transverse i j) = 4 := by
  have he : transverse i j = ((univ.erase i).erase j) ×ˢ (univ : Finset Bool) := by
    ext ⟨k,s⟩
    simp [transverse, and_comm]
  rw [he, card_product, card_erase_of_mem (by simp [h.ne.symm]),
    card_erase_of_mem (mem_univ i)]
  decide

private lemma unit_distinct (hn : ∀ i, 3 ≤ n i) (i : Axis) :
    (1 : ZMod (n i)) ≠ -1 := by
  intro h
  have he : ((2 : ℕ) : ZMod (n i)) = 0 := by
    rw [Nat.cast_ofNat, one_add_one_eq_two.symm]
    exact eq_neg_iff_add_eq_zero.mp h
  have hd := (ZMod.natCast_eq_zero_iff 2 (n i)).mp he
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  have := hn i
  omega

private lemma signed_inj (hn : ∀ i, 3 ≤ n i) :
    Function.Injective (delta (unit n)) := by
  rintro ⟨k,s⟩ ⟨l,t⟩ eq
  have : Fact (1 < n k) := ⟨by have := hn k; omega⟩
  have he := congrFun eq k
  by_cases h : k = l
  · subst l
    cases s <;> cases t <;>
      simp [delta, unit, unit_distinct hn k, (unit_distinct hn k).symm] at he ⊢
  · cases s <;> cases t <;> simp [delta, unit, h] at he

private lemma coord_side (hn : ∀ i, 3 ≤ n i) (x : Box n) (i j k : Axis)
    (hk : k ≠ i ∧ k ≠ j) (s : Bool) :
    Function.Injective (fun b : Bool × Bool =>
       (wall x i j (k,b.1) (some (s,b.2))).1) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  have h : k ≠ leg j i s := by cases s <;> simp [leg, hk.1, hk.2]
  have h₁ : Fact (1 < n k) := ⟨by have := hn k; omega⟩
  have h₂ : Fact (1 < n (leg j i s)) := ⟨by have := hn (leg j i s); omega⟩
  have ha := congrFun eq k
  have hb := congrFun eq (leg j i s)
  apply Prod.ext
  · cases a <;> cases c <;> cases b <;> cases d <;> simp [wall, unit, h] at ha ⊢
  · cases b <;> cases d <;> cases a <;> cases c <;> simp [wall, unit, h.symm] at hb ⊢


private lemma main_side {i j k : Axis} (h : i < j) (hk : k ≠ i ∧ k ≠ j) (s : Bool) :
    (i,j) ≠ plane (leg i j s) k := by
  rw [← show plane i j = (i,j) by simp [plane, h.le], ne_eq, plane_eq]
  grind

lemma wall_injective (hn : ∀ i, 3 ≤ n i) (x : Box n) {i j : Axis} (h : i < j) :
    Set.InjOn (fun p : (Axis × Bool) × Wall => wall x i j p.1 p.2)
      (↑(transverse i j ×ˢ (univ : Finset Wall)) : Set ((Axis × Bool) × Wall)) := by
  rintro ⟨⟨k,a⟩,s⟩ h₁ ⟨⟨l,b⟩,t⟩ h₂ he
  simp [transverse] at h₁ h₂
  have hp := congrArg Prod.snd he
  have hx := congrArg Prod.fst he
  rcases s with _ | ⟨u,v⟩ <;> rcases t with _ | ⟨w,z⟩
  · have := signed_inj hn (add_left_cancel hx)
    exact congrArg (fun p : Axis × Bool => (p,(none : Wall))) this
  · exact (main_side h h₂ w hp).elim
  · exact (main_side h h₁ u hp.symm).elim
  · change plane (leg i j u) k = plane (leg i j w) l at hp
    have hu : leg i j u ≠ l := by cases u <;> simp [leg,Ne.symm h₂.1, Ne.symm h₂.2]
    obtain ⟨heq,rfl⟩ := (plane_eq.mp hp).resolve_right (fun hs => hu hs.1)
    have : u = w := by cases u <;> cases w <;> simp [leg,h.ne,h.ne.symm] at heq ⊢
    subst w
    have hh : (a,v) = (b,z) := coord_side hn x i j k h₁ u hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
    rfl

lemma wall_ne (hn : ∀ i, 3 ≤ n i) (x : Box n) {i j : Axis} (h : i < j)
    (a : Axis × Bool) (ha : a ∈ transverse i j) (w : Wall) :
    wall x i j a w ≠ (x,i,j) := by
  rcases a with ⟨k,s⟩
  simp [transverse] at ha
  intro he
  rcases w with _ | ⟨u,v⟩
  · have : Fact (1 < n k) := ⟨by have := hn k; omega⟩
    have hh := congrFun (congrArg Prod.fst he) k
    cases s <;> simp [wall,delta,unit] at hh
  · exact main_side h ha u (congrArg Prod.snd he).symm

/-- An upper bound by the other five members of each incident cube. -/
def CubeControl (E : Address n → ℝ) : Prop :=
  ∀ x i j, i < j → ∀ a ∈ transverse i j, E (x,i,j) ≤ 5 * ∑ w, E (wall x i j a w)

variable [∀ i, NeZero (n i)]

/-- Besides one other marked plaquette, there are at least three disjoint
sets of five faces on which the energy of the first must also be paid. -/
theorem cost_away (hn : ∀ i, 3 ≤ n i) {E : Address n → ℝ} (hE : ∀ p, 0 ≤ E p)
    (hc : CubeControl E) (p q : Address n) (hp : p.2.1 < p.2.2) (h : p ≠ q) :
    3 * E p ≤ 5 * ((∑ t, E t) - E p - E q) := by
  rcases p with ⟨x,i,j⟩
  let f (z : (Axis × Bool) × Wall) := wall x i j z.1 z.2
  let t := transverse i j
  let hit (a : Axis × Bool) := ∃ w, wall x i j a w = q
  let good := t.filter (fun a => ¬hit a)
  have hi := wall_injective hn x hp
  have he : #(t.filter hit) ≤ 1 := by
    refine card_le_one.mpr ?_
    intro a ha b hb
    obtain ⟨ha,w,hw⟩ := mem_filter.mp ha
    obtain ⟨hb,v,hv⟩ := mem_filter.mp hb
    exact congrArg Prod.fst (hi (x₁ := (a,w)) (by simpa using ha)
      (x₂ := (b,v)) (by simpa using hb) (hw.trans hv.symm))
  have hg : 3 ≤ #good := by
    have hh := card_filter_add_card_filter_not (s := t) hit
    have ht : #t = 4 := transverse_card hp
    unfold good
    omega
  let S := good ×ˢ (univ : Finset Wall)
  have hin : Set.InjOn f (↑S : Set _) := by
    apply hi.mono
    intro z hz
    obtain ⟨hz,hw⟩ := mem_product.mp (show z ∈ S from hz)
    exact mem_product.mpr ⟨(mem_filter.mp hz).1,hw⟩
  have hp' : (x,i,j) ∉ S.image f := by
    intro hz
    obtain ⟨⟨a,w⟩,ha,hw⟩ := mem_image.mp hz
    exact wall_ne hn x hp a (mem_filter.mp (mem_product.mp ha).1).1 w hw
  have hq : q ∉ S.image f := by
    intro hz
    obtain ⟨⟨a,w⟩,ha,hw⟩ := mem_image.mp hz
    exact (mem_filter.mp (mem_product.mp ha).1).2 ⟨w,hw⟩
  have hs : ∑ t ∈ insert (x,i,j) (insert q (S.image f)), E t ≤ ∑ t, E t :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun t _ _ => hE t)
  rw [sum_insert (by simp [h, hp']), sum_insert hq, sum_image hin, sum_product] at hs
  calc
    _ ≤ (#good : ℝ) * E (x,i,j) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (hE _)
    _ = ∑ _ ∈ good, E (x,i,j) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ good, 5 * ∑ w, E (f (a,w)) :=
      sum_le_sum (fun a ha => hc x i j hp a (mem_filter.mp ha).1)
    _ ≤ _ := by rw [← mul_sum]; linarith

theorem pair (hn : ∀ i, 3 ≤ n i) {E : Address n → ℝ} (hE : ∀ p, 0 ≤ E p)
    (hc : CubeControl E) (p q : Address n)
    (hp : p.2.1 < p.2.2) (hq : q.2.1 < q.2.2) (h : p ≠ q) :
    E p + E q ≤ 10/13 * ∑ t, E t := by
  linarith [cost_away hn hE hc p q hp h, cost_away hn hE hc q p hq h.symm]


omit [∀ i, NeZero (n i)] in
lemma cube_control {E : Address n → ℝ} (f : Box n → Axis → Axis → ℝ)
    (he : ∀ x i j, i ≠ j → E (x, plane i j) = f x i j)
    (hc : ∀ (x : Box n) (i j k : Axis), i < j → k ≠ i → k ≠ j →
      let S := f x i k + f (x + unit n j) i k + f x j k + f (x + unit n i) j k
      f x i j ≤ 5 * (f (x + unit n k) i j + S) ∧
      f (x + unit n k) i j ≤ 5 * (f x i j + S)) :
    CubeControl E := by
  rintro x i j h ⟨k,s⟩ ha
  have hp : plane i j = (i,j) := by simp [plane, h.le]
  have hef (y) : E (y,i,j) = f y i j := hp ▸ he y i j h.ne
  simp [transverse] at ha
  have hik (y) := he y i k (Ne.symm ha.1)
  have hjk (y) := he y j k (Ne.symm ha.2)
  cases s
  · simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, wall,
      leg, delta, Bool.false_eq_true, ite_false, ite_true, add_zero, hef, hik, hjk]
    linarith only [(hc x i j k h ha.1 ha.2).1]
  · have hb := (hc (x + -unit n k) i j k h ha.1 ha.2).2
    rw [add_assoc, neg_add_cancel, add_zero] at hb
    simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, wall,
      leg, delta, Bool.false_eq_true, ite_false, ite_true, add_zero, hef, hik, hjk]
    linarith only [hb]

def flux (A : Links (Box n)) (x : Box n) (i j : Axis) : ℝ :=
  A (x + unit n i,j) - A (x,j) - (A (x + unit n j,i) - A (x,i))

lemma five (a b c d e : ℝ) :
    (a+b+c+d+e)^2 ≤ 5 * (a^2+b^2+c^2+d^2+e^2) := by
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 5)))
    (f := ![a,b,c,d,e])
  simpa [Fin.sum_univ_succ, add_assoc] using h

omit [∀ i, NeZero (n i)] in
lemma curl_control (A : Links (Box n)) :
    CubeControl (fun t => (curl (unit n) A t)^2) := by
  apply cube_control (fun x i j => (flux A x i j)^2)
  · intro x i j h
    rcases lt_or_gt_of_ne h with h | h
    · simp [curl, flux, plane, h.le, h]
    · simp [curl, flux, plane, h.le, h]
      ring
  intro x i j k _ _ _
  have hid : flux A (x + unit n k) i j = flux A x i j +
      flux A (x + unit n j) i k - flux A x i k + flux A x j k - flux A (x + unit n i) j k := by
    unfold flux
    rw [add_right_comm x (unit n k) (unit n i), add_right_comm x (unit n k) (unit n j),
        add_right_comm x (unit n j) (unit n i)]
    ring
  dsimp only
  rw [hid]
  constructor
  · have hh := five (flux A (x + unit n k) i j) (flux A x i k)
        (-flux A (x + unit n j) i k) (-flux A x j k) (flux A (x + unit n i) j k)
    rw [hid] at hh
    linarith only [hh]
  · linarith only [five (flux A x i j) (-flux A x i k) (flux A (x + unit n j) i k)
        (flux A x j k) (-flux A (x + unit n i) j k)]

theorem maxwell_pair (hn : ∀ i, 3 ≤ n i)
    (A : Links (Box n)) (p q : Address n)
    (hp : p.2.1 < p.2.2) (hq : q.2.1 < q.2.2) (h : p ≠ q) :
    (curl (unit n) A p)^2 + (curl (unit n) A q)^2 ≤ 10/13 * ‖curl (unit n) A‖^2 := by
  simpa [EuclideanSpace.norm_sq_eq] using
    pair hn (fun t => sq_nonneg _) (curl_control A) p q hp hq h


open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates SU2WilsonBlockIntegration
open WilsonBianchi (potential_inverse potential_conjugate)

private lemma product_cost (a b c d e : SU2) :
    potential (a*b*c*d*e) ≤ 5 * (potential a + potential b + potential c +
      potential d + potential e) := by
  let u (g : SU2) := ‖quaternion g - 1‖
  have ht := WilsonBianchi.norm_product_sub_one_le [a,b,c,d,e]
  simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, ← mul_assoc, ← add_assoc] at ht
  have h := (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans (five (u a) (u b) (u c) (u d) (u e))
  unfold u at h
  simp_rw [norm_quaternion_sub_one_sq] at h
  linarith

private lemma both (a b c d e f : SU2) (h : a*b*c*d*e*f = 1) :
    potential a ≤ 5 * (potential d + (potential e + potential b + potential c + potential f)) ∧
    potential d ≤ 5 * (potential a + (potential e + potential b + potential c + potential f)) := by
  have ha : a = (b*c*d*e*f)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using h)
  have hd : d = (e*f*a*b*c)⁻¹ := by
    rw [ha]
    group
  constructor
  · rw [ha, potential_inverse]
    linarith [product_cost b c d e f]
  · rw [hd, potential_inverse]
    linarith [product_cost e f a b c]

def plaquette (U : Field (Box n) SU2) (x : Box n) (i j : Axis) :=
  face (unit n) U x (i,false) (j,false)

def weight (U : Field (Box n) SU2) (p : Address n) : ℝ :=
  if p.2.1 < p.2.2 then potential (plaquette U p.1 p.2.1 p.2.2) else 0

omit [∀ i, NeZero (n i)] in
theorem wilson_control (U : Field (Box n) SU2) : CubeControl (weight U) := by
  apply cube_control (fun x i j => potential (plaquette U x i j))
  · intro x i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · simp [weight, plane, h.le, h]
    · simp only [weight, plane, min_eq_right h.le, max_eq_left h.le, ite_eq_left h, plaquette]
      rw [face_swap, potential_inverse]
  intro x i j k _ _ _
  let f := plaquette U
  have hh := both (f x i j) (U (x,j) * f (x + unit n j) i k * (U (x,j))⁻¹)
    (f x j k) (U (x,k) * f (x + unit n k) i j * (U (x,k))⁻¹)⁻¹
    (f x i k)⁻¹ (U (x,i) * f (x + unit n i) j k * (U (x,i))⁻¹)⁻¹ (by
      simp only [f, plaquette, face, CenteredWords.read, delta, Bool.false_eq_true, ite_false,
        add_right_comm x (unit n i) (unit n j), add_right_comm x (unit n i) (unit n k),
        add_right_comm x (unit n j) (unit n k)]
      group)
  simpa only [potential_inverse, potential_conjugate] using hh

theorem weight_sum (U : Field (Box n) SU2) :
    ∑ p, weight U p = action (unit n) U := by
  rw [action, Fintype.sum_prod_type]
  unfold planeCost
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have h := sum_subtype (F := inferInstanceAs (Fintype (StrongCouplingCrossing.Plane 4)))
    (p := fun p : Axis × Axis => p.1 < p.2)
    (univ.filter fun p : Axis × Axis => p.1 < p.2) (by simp)
    (fun p => potential (plaquette U x p.1 p.2))
  rw [sum_filter] at h
  exact h

theorem wilson_pair (hn : ∀ i, 3 ≤ n i)
    (U : Field (Box n) SU2) (p q : Address n)
    (hp : p.2.1 < p.2.2) (hq : q.2.1 < q.2.2) (h : p ≠ q) :
    weight U p + weight U q ≤ 10/13 * action (unit n) U := by
  rw [← weight_sum]
  refine pair hn ?_ (wilson_control U) p q hp hq h
  intro t
  unfold weight
  split
  · have hpos (g : SU2) : 0 ≤ potential g := by
      have hh := sq_nonneg ‖quaternion g - 1‖
      rw [norm_quaternion_sub_one_sq] at hh
      linarith
    exact hpos _
  · exact le_rfl

section Gaussian

open MeasureTheory Module _root_.ProbabilityTheory
open Mettapedia.ProbabilityTheory.GaussianImageTail (tail)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (A : Fin 3 → E →ₗ[ℝ] Links (Box n))

/-- The energy of one three-color curl in standard normal coordinates. -/
def faceSq (p : Address n) (x : E) : ℝ :=
  ∑ c, (curl (unit n) (A c x) p)^2

def readPair (p q : Address n) : E →ₗ[ℝ] EuclideanSpace ℝ (Fin 3 × Bool) where
  toFun x := WithLp.toLp 2 fun z => curl (unit n) (A z.1 x) (if z.2 then p else q)
  map_add' x y := by ext; simp
  map_smul' t x := by ext; simp

omit [∀ i, NeZero (n i)] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma readPair_sq (p q : Address n) (x : E) :
    ‖readPair A p q x‖^2 = faceSq A p x + faceSq A q x := by
  simp [EuclideanSpace.real_norm_sq_eq, readPair, faceSq, Fintype.sum_prod_type,
    sum_add_distrib]

/-- Joint Gaussian tail after any linear conditioning that preserves the
curl energy bound. The six-dimensional read is independent of the number
of other normal coordinates used to realize the field. -/
theorem simultaneous (hn : ∀ i, 3 ≤ n i)
    (hA : ∀ x, ∑ c, ‖curl (unit n) (A c x)‖^2 ≤ ‖x‖^2)
    (p q : Address n) (hp : p.2.1 < p.2.2) (hq : q.2.1 < q.2.2) (h : p ≠ q) (R : ℝ) :
    (stdGaussian E).real {x | R^2 ≤ faceSq A p x ∧ R^2 ≤ faceSq A q x} ≤
      13^3 * Real.exp (-(6/5)*R^2) := by
  have hb (x : E) : ‖readPair A p q x‖^2 ≤ 10/13 * ‖x‖^2 := by
    rw [readPair_sq, faceSq, faceSq, ← sum_add_distrib]
    apply le_trans (sum_le_sum (s := univ)
      (fun c _ => maxwell_pair hn (A c x) p q hp hq h))
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hA x) (by norm_num)
  have hc : finrank ℝ (readPair A p q).range ≤ 6 := by
    refine le_trans (readPair A p q).range.finrank_le ?_
    simp
  have ht := tail (readPair A p q) hb (θ := 3/5) (by norm_num) (by norm_num) (2*R^2)
  refine le_trans (measureReal_mono ?_) (ht.trans ?_)
  · rintro x ⟨hp',hq'⟩
    change 2*R^2 ≤ ‖readPair A p q x‖^2
    rw [readPair_sq, two_mul]
    exact add_le_add hp' hq'
  rw [show -(3/5 : ℝ)*(2*R^2) = -(6/5)*R^2 by ring,
    show (1 : ℝ)/(1 - 2 * (3/5 * (10/13))) = 13 by norm_num]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hs : (1:ℝ) ≤ √13 := by exact Real.one_le_sqrt.mpr (by norm_num)
  refine le_trans (pow_le_pow_right₀ hs hc) ?_
  rw [show 6 = 2*3 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]

end Gaussian
end Mettapedia.QuantumTheory.YangMills.PlaquetteSeparation
