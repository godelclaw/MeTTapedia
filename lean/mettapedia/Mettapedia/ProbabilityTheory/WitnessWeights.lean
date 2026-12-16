import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mettapedia.Algebra.QuantaleWeakness
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# When may hidden witnesses be counted as worlds?

Positive odds parameterize all independent Bernoulli priors with full support.
A zero count removes a world by conditioning. The criterion concerns a single query.
-/
namespace Mettapedia.ProbabilityTheory.WitnessWeights
open Finset
variable {n : ℕ}

abbrev World (n : ℕ) := Fin n → Bool

structure Profile (n : ℕ) where
  q : World n → Bool
  m : World n → ℕ

/-- Count actual extensions of each world. No pair events enter this definition. -/
def ofWitnesses {H : Type*} (q : World n → Bool) (w : World n → Finset H) : Profile n :=
  ⟨q, fun x => Algebra.QuantaleWeakness.bennettWeakness (w x)⟩

def splice (s x y : World n) : World n := fun i => if s i then x i else y i

/-- Closure under splicing encodes both rectangular support and separation of dependencies. -/
def Split (P : Profile n) (s : World n) : Prop :=
  ∀ x y, P.m x ≠ 0 → P.m y ≠ 0 →
    P.q (splice s x y) = P.q x ∧ P.m (splice s x y) = P.m y

def Valid (P : Profile n) : Prop := ∃ x, P.m x ≠ 0

def live (P : Profile n) (x : World n) : ℕ := if P.m x = 0 then 0 else 1
def yes (P : Profile n) (f : World n → ℕ) (x : World n) : ℕ :=
  if P.q x then f x else 0

def weight {R : Type*} [CommMonoid R] (z : Fin n → R) (x : World n) : R :=
  ∏ i, z i ^ (x i).toNat

def mass {R : Type*} [CommSemiring R] (z : Fin n → R) (f : World n → ℕ) : R :=
  ∑ x, (f x : R) * weight z x

noncomputable def posterior (P : Profile n) (z : Fin n → ℝ) (f : World n → ℕ) : ℝ :=
  mass z (yes P f) / mass z f

def Safe (P : Profile n) : Prop :=
  ∀ z : Fin n → ℝ, (∀ i, 0 < z i) → posterior P z (live P) = posterior P z P.m

theorem mass_pos {f : World n → ℕ} (h : ∃ x, f x ≠ 0)
    {z : Fin n → ℝ} (hz : ∀ i, 0 < z i) : 0 < mass z f := by
  have hw (x : World n) : 0 < weight z x := prod_pos fun i _ => pow_pos (hz i) _
  obtain ⟨x,hx⟩ := h
  exact sum_pos' (fun y _ => mul_nonneg (Nat.cast_nonneg _) (hw y).le)
    ⟨x, mem_univ _, mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hx) (hw x)⟩

theorem live_valid {P : Profile n} (h : Valid P) : ∃ x, live P x ≠ 0 := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x, by simp [live,hx]⟩

private def swapPair (s : World n) : World n × World n ≃ World n × World n :=
  let f := fun t : World n × World n => (splice s t.2 t.1, splice s t.1 t.2)
  have h : Function.Involutive f := by
    intro t
    apply Prod.ext <;> funext i <;> cases hs : s i <;> simp [f, splice, hs]
  ⟨f,f,h,h⟩

theorem split_safe {P : Profile n} (hv : Valid P) {s} (hs : Split P s) : Safe P := by
  intro z hz
  unfold posterior
  rw [div_eq_div_iff (mass_pos (live_valid hv) hz).ne' (mass_pos hv hz).ne', mul_comm (mass z (yes P P.m))]
  unfold mass
  rw [Fintype.sum_mul_sum, Fintype.sum_mul_sum]
  suffices (∑ t : World n × World n, (yes P (live P) t.1 : ℝ) * weight z t.1 *
      ((P.m t.2 : ℝ) * weight z t.2)) =
      ∑ t : World n × World n, (live P t.1 : ℝ) * weight z t.1 *
      ((yes P P.m t.2 : ℝ) * weight z t.2) by
    simpa only [Fintype.sum_prod_type] using this
  -- Recombine the query at y with the count at y, across the two outputs.
  symm
  apply Fintype.sum_equiv (swapPair s)
  rintro ⟨x,y⟩
  let a := splice s y x
  let b := splice s x y
  change (live P x : ℝ) * weight z x * ((yes P P.m y : ℝ) * weight z y) =
    (yes P (live P) a : ℝ) * weight z a * ((P.m b : ℝ) * weight z b)
  have hab : P.m x ≠ 0 ∧ P.m y ≠ 0 ↔ P.m a ≠ 0 ∧ P.m b ≠ 0 := by
    constructor
    · rintro ⟨hx,hy⟩
      exact ⟨(hs y x hy hx).2.trans_ne hx, (hs x y hx hy).2.trans_ne hy⟩
    · rintro ⟨ha,hb⟩
      have e : splice s b a = x := by funext i; cases h : s i <;> simp [a,b,splice,h]
      have d : splice s a b = y := by funext i; cases h : s i <;> simp [a,b,splice,h]
      exact ⟨e ▸ (hs b a hb ha).2.trans_ne ha, d ▸ (hs a b ha hb).2.trans_ne hb⟩
  by_cases h : P.m x ≠ 0 ∧ P.m y ≠ 0
  · have hw : weight z x * weight z y = weight z a * weight z b := by
      unfold weight
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      cases hi : s i <;> simp [a,b,splice,hi,mul_comm]
    have hq : P.q a = P.q y := (hs y x h.2 h.1).1
    have hm : P.m b = P.m y := (hs x y h.1 h.2).2
    cases hy : P.q y <;> simp [yes, live, hq, hy, h.1, (hab.mp h).1, hm]
    rw [mul_left_comm, hw, mul_left_comm]
  · have k := mt hab.mpr h
    have zero {u v : World n} (hh : ¬ (P.m u ≠ 0 ∧ P.m v ≠ 0)) :
        P.m u = 0 ∨ P.m v = 0 := by tauto
    rcases zero h with h₁|h₁ <;> rcases zero k with h₂|h₂ <;> simp [live,yes,h₁,h₂]

open MvPolynomial
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ

noncomputable section

private def bits (x : World n) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (x i).toNat

@[simp] private theorem bits_at (x : World n) (i : Fin n) : bits x i = (x i).toNat := by
  simp [bits]

private theorem bits_inj : Function.Injective (bits (n := n)) := by
  intro x y he
  funext i
  have h := DFunLike.congr_fun he i
  rw [bits_at,bits_at] at h
  cases hx : x i <;> cases hy : y i <;> simp_all

noncomputable def poly (f : World n → ℕ) : Poly n :=
  ∑ x, monomial (bits x) (f x : ℝ)

private theorem read_poly (f : World n → ℕ) (x : World n) :
    coeff (bits x) (poly f) = (f x : ℝ) := by
  simp [poly, coeff_sum, coeff_monomial, bits_inj.eq_iff]

theorem eval_poly (f : World n → ℕ) (z : Fin n → ℝ) : eval z (poly f) = mass z f := by
  unfold poly mass
  rw [map_sum]
  apply sum_congr rfl
  intro x _
  rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp [weight]

theorem linear_poly (f : World n → ℕ) (i : Fin n) : degreeOf i (poly f) ≤ 1 := by
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro x _
  apply degreeOf_le_iff.mpr
  intro u hu
  rw [mem_support_iff, coeff_monomial] at hu
  by_cases e : bits x = u
  · rw [← e,bits_at]
    exact Bool.toNat_le _
  · simp [e] at hu

private def part (s x : World n) := bits (splice s x (fun _ => false))
private def rest (s x : World n) := bits (splice s (fun _ => false) x)

/-- Disjoint variables turn coefficient convolution into a single product. -/
private theorem read_mul (s x : World n) (a g : Poly n)
    (ha : ∀ i, s i = false → degreeOf i a = 0)
    (hg : ∀ i, s i = true → degreeOf i g = 0) :
    coeff (bits x) (a * g) = coeff (part s x) a * coeff (rest s x) g := by
  rw [coeff_mul, sum_eq_single_of_mem (part s x, rest s x)]
  · rw [mem_antidiagonal]
    ext i
    cases h : s i <;> simp [part,rest,splice,h]
  · rintro ⟨u,v⟩ hne ne
    rw [mem_antidiagonal] at hne
    by_cases hu : coeff u a = 0
    · simp [hu]
    by_cases hv : coeff v g = 0
    · simp [hv]
    exfalso
    apply ne
    have H (i : Fin n) : u i = part s x i ∧ v i = rest s x i := by
      have e : u i + v i = (x i).toNat := by
        simpa using DFunLike.congr_fun hne i
      cases hi : s i
      · have d := monomial_le_degreeOf i (mem_support_iff.mpr hu)
        rw [ha i hi] at d
        simp [part,rest,splice,hi]
        omega
      · have d := monomial_le_degreeOf i (mem_support_iff.mpr hv)
        rw [hg i hi] at d
        simp [part,rest,splice,hi]
        omega
    exact Prod.ext (Finsupp.ext fun i => (H i).1) (Finsupp.ext fun i => (H i).2)

private theorem factors {A B C D : Poly n} (ha : A ≠ 0) (e : A * D = B * C) :
    ∃ a b g h : Poly n, A = a*g ∧ B = b*g ∧ C = a*h ∧ D = b*h := by
  let := UniqueFactorizationMonoid.toGCDMonoid (Poly n)
  obtain ⟨a,b,ea,eb,u⟩ := extract_gcd A B
  let g := gcd A B
  have cop : IsRelPrime a b := fun _ h k => isUnit_of_dvd_unit (dvd_gcd h k) u
  have hn : g * a ≠ 0 := ea ▸ ha
  have f : a * D = b * C := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul hn : g ≠ 0)
    rw [← mul_assoc, ← mul_assoc, ← ea, ← eb, e]
  obtain ⟨h,hh⟩ := cop.dvd_of_dvd_mul_left (show a ∣ b*C from ⟨D,f.symm⟩)
  refine ⟨a,b,g,h,ea.trans (mul_comm ..),eb.trans (mul_comm ..),hh,?_⟩
  apply mul_left_cancel₀ (right_ne_zero_of_mul hn : a ≠ 0)
  rw [f,hh,mul_left_comm]

private theorem separate {a g : Poly n} (ha : a ≠ 0) (hg : g ≠ 0) (i : Fin n)
    (lin : degreeOf i (a*g) ≤ 1) (h : degreeOf i a ≠ 0) : degreeOf i g = 0 := by
  rw [degreeOf_mul_eq ha hg] at lin
  omega

private theorem tensor_split (P : Profile n) (s : World n) (a b g h : World n → ℝ)
    (ea : ∀ x y, (live P (splice s x y) : ℝ) = a x * g y)
    (eb : ∀ x y, (yes P (live P) (splice s x y) : ℝ) = b x * g y)
    (ec : ∀ x y, (P.m (splice s x y) : ℝ) = a x * h y) : Split P s := by
  intro x y hx hy
  have self (t : World n) : splice s t t = t := by funext i; simp [splice]
  have ax : a x * g x = 1 := by simpa [self, live,hx] using (ea x x).symm
  have ay : a y * g y = 1 := by simpa [self, live,hy] using (ea y y).symm
  have nz := mul_ne_zero (left_ne_zero_of_mul (ax.trans_ne one_ne_zero))
    (right_ne_zero_of_mul (ay.trans_ne one_ne_zero))
  have hz : P.m (splice s x y) ≠ 0 := by
    intro e
    simpa [live,e] using (ea x y).trans_ne nz
  have ag : a x * g y = 1 := by simpa [live,hz] using (ea x y).symm
  have aa := mul_right_cancel₀ (right_ne_zero_of_mul (ay.trans_ne one_ne_zero))
    (ag.trans ay.symm)
  constructor
  · have ew : (yes P (live P) (splice s x y) : ℝ) = yes P (live P) x := by
      have gg := mul_left_cancel₀ (left_ne_zero_of_mul (ax.trans_ne one_ne_zero))
        (ag.trans ax.symm)
      rw [eb,gg,← eb,self]
    cases he : P.q (splice s x y) <;> cases hf : P.q x <;>
      first | rfl | simp [yes,live,he,hf,hx,hz] at ew
  · have ew : (P.m (splice s x y) : ℝ) = P.m y := by rw [ec,aa,← ec,self]
    exact_mod_cast ew

theorem identity_split {P : Profile n}
    (e : poly (live P) * poly (yes P P.m) = poly (yes P (live P)) * poly P.m) :
    ∃ s, Split P s := by
  by_cases he : ∃ t, P.m t ≠ 0 ∧ P.q t = true
  case neg =>
    refine ⟨fun _ => false, ?_⟩
    intro x y hx hy
    have d : splice (fun _ => false) x y = y := by funext; simp [splice]
    simp [d, show P.q x ≠ true from fun h => he ⟨x,hx,h⟩,
      show P.q y ≠ true from fun h => he ⟨y,hy,h⟩]
  obtain ⟨t,ht,htq⟩ := he
  have nz (f : World n → ℕ) (h : f t ≠ 0) : poly f ≠ 0 := by
    intro eq
    simpa [eq,h] using (read_poly f t).symm
  have na := nz (live P) (by simp [live,ht])
  have nb := nz (yes P (live P)) (by simp [yes,live,ht,htq])
  have nc := nz P.m ht
  obtain ⟨a,b,g,h,ea,eb,ec,ed⟩ := factors na e
  rw [ea] at na
  rw [eb] at nb
  rw [ec] at nc
  let s : World n := fun i => decide (degreeOf i a ≠ 0 ∨ degreeOf i b ≠ 0)
  have no (i) (hi : s i = false) : degreeOf i a = 0 ∧ degreeOf i b = 0 := by
    simpa [s] using hi
  have ng (i) (hi : s i = true) : degreeOf i g = 0 := by
    rcases (of_decide_eq_true hi : degreeOf i a ≠ 0 ∨ degreeOf i b ≠ 0) with u|u
    · exact separate (left_ne_zero_of_mul na) (right_ne_zero_of_mul na) i
        (ea ▸ linear_poly (live P) i) u
    · exact separate (left_ne_zero_of_mul nb) (right_ne_zero_of_mul nb) i
        (eb ▸ linear_poly _ i) u
  have nh (i) (hi : s i = true) : degreeOf i h = 0 := by
    rcases (of_decide_eq_true hi : degreeOf i a ≠ 0 ∨ degreeOf i b ≠ 0) with u|u
    · exact separate (left_ne_zero_of_mul na) (right_ne_zero_of_mul nc) i
        (ec ▸ linear_poly _ i) u
    · exact separate (left_ne_zero_of_mul nb) (right_ne_zero_of_mul nc) i
        (ed ▸ linear_poly _ i) u
  have pa (x y) : part s (splice s x y) = part s x := by
    ext i
    cases hi : s i <;> simp [part,splice,hi]
  have re (x y) : rest s (splice s x y) = rest s y := by
    ext i
    cases hi : s i <;> simp [rest,splice,hi]
  refine ⟨s,tensor_split P s (fun x => coeff (part s x) a) (fun x => coeff (part s x) b)
    (fun x => coeff (rest s x) g) (fun x => coeff (rest s x) h) ?_ ?_ ?_⟩
  · intro x y
    rw [← read_poly, ea, read_mul s _ a g (fun i hi => (no i hi).1) ng,pa,re]
  · intro x y
    rw [← read_poly, eb, read_mul s _ b g (fun i hi => (no i hi).2) ng,pa,re]
  · intro x y
    rw [← read_poly, ec, read_mul s _ a h (fun i hi => (no i hi).1) nh,pa,re]

abbrev Grid (n : ℕ) := Fin n → Fin 3

def odds (k : Grid n) (i : Fin n) : ℕ := (k i).val + 1

def MatchAt (P : Profile n) (k : Grid n) : Prop :=
  mass (odds k) (live P) * mass (odds k) (yes P P.m) =
    mass (odds k) (yes P (live P)) * mass (odds k) P.m

private theorem cast_mass (f : World n → ℕ) (z : Fin n → ℕ) :
    ((mass z f : ℕ) : ℝ) = mass (fun i => (z i : ℝ)) f := by
  simp [mass,weight]

theorem match_iff {P : Profile n} (hv : Valid P) (k : Grid n) :
    MatchAt P k ↔ posterior P (fun i => (odds k i : ℝ)) (live P) =
      posterior P (fun i => (odds k i : ℝ)) P.m := by
  have hp : ∀ i, 0 < (odds k i : ℝ) := by intro i; unfold odds; positivity
  unfold MatchAt posterior
  rw [div_eq_div_iff (mass_pos (live_valid hv) hp).ne' (mass_pos hv hp).ne',
    mul_comm (mass _ (yes P P.m)), eq_comm, ← Nat.cast_inj (R := ℝ)]
  simp only [Nat.cast_mul,cast_mass]

theorem grid_identity {P : Profile n} (e : ∀ k, MatchAt P k) :
    poly (live P) * poly (yes P P.m) = poly (yes P (live P)) * poly P.m := by
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ => {1,2,3})
  · intro i
    have card : ({1,2,3} : Finset ℝ).card = 3 := by norm_num
    rw [card]
    have bound (f g : World n → ℕ) : degreeOf i (poly f * poly g) ≤ 2 :=
      (degreeOf_mul_le ..).trans (Nat.add_le_add (linear_poly f i) (linear_poly g i))
    exact lt_of_le_of_lt ((degreeOf_sub_le ..).trans (max_le (bound ..) (bound ..))) (by decide)
  · intro z hz
    have values (i) : ∃ t : Fin 3, z i = ((t.val + 1 : ℕ) : ℝ) := by
      have hh := hz i
      simp only [mem_insert, mem_singleton] at hh
      rcases hh with h|h|h
      · exact ⟨0, by norm_num [h]⟩
      · exact ⟨1, by norm_num [h]⟩
      · exact ⟨2, by norm_num [h]⟩
    choose k hk using values
    have ez : z = fun i => (odds k i : ℝ) := funext hk
    have he := congrArg (Nat.cast : ℕ → ℝ) (e k)
    rw [ez, map_sub, map_mul, map_mul, sub_eq_zero]
    simpa only [Nat.cast_mul, cast_mass, eval_poly] using he

theorem safe_iff_split {P : Profile n} (hv : Valid P) :
    Safe P ↔ ∃ s, Split P s := by
  constructor
  · intro h
    apply identity_split
    apply grid_identity
    intro k
    exact (match_iff hv k).mpr (h _ (by intro i; unfold odds; positivity))
  · rintro ⟨_,hs⟩
    exact split_safe hv hs

theorem safe_iff_grid {P : Profile n} (hv : Valid P) :
    Safe P ↔ ∀ k, MatchAt P k :=
  ⟨fun h k => (match_iff hv k).mpr (h _ (by intro i; unfold odds; positivity)),
    fun h => (safe_iff_split hv).mpr (identity_split (grid_identity h))⟩

end
end Mettapedia.ProbabilityTheory.WitnessWeights
