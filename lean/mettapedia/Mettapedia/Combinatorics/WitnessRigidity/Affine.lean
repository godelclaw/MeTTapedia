import Mettapedia.Combinatorics.WitnessRigidity.Ternary
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Rigidity of affine predictors

Two affine forms over the ternary field may both predict bits correctly
except on a common small set of inputs. If each actually takes the third
value on at least a quarter of the cube, the forms agree up to a bit flip.
The proof tests one edge and one square at a time.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [DecidableEq ι] {Y y : Finset ι} {i j : ι}

abbrev F := ZMod 3

section Slopes
variable {K : Type*} [Field K]

def slope (g : Finset ι → K) (i : ι) : K := g {i} - g ∅

variable {g h : Finset ι → K}

theorem LinearForm.step (hg : LinearForm g) (hi : i ∉ y) :
    g (insert i y) = g y + slope g i := by
  obtain ⟨a,b,e⟩ := hg
  simp only [slope, e, sum_insert hi, sum_empty, sum_singleton]
  ring

omit [DecidableEq ι] in
theorem LinearForm.expand (hg : LinearForm g) (y : Finset ι) :
    g y = g ∅ + ∑ i ∈ y, slope g i := by
  obtain ⟨a,b,e⟩ := hg
  simp [slope, e]

omit [DecidableEq ι] in
theorem LinearForm.congr_on (hg : LinearForm g) (hh : LinearForm h)
    (hs : ∀ i ∈ Y, slope g i = slope h i) (hy : y ⊆ Y) :
    g y - h y = g ∅ - h ∅ := by
  rw [hg.expand y, hh.expand y, sum_congr rfl (fun i hi => hs i (hy hi))]
  ring

end Slopes

variable {g h : Finset ι → F}

def miss (a : F) : ℕ := if a = 2 then 1 else 0

def misses (Y : Finset ι) (g : Finset ι → F) : ℕ := ∑ y ∈ Y.powerset, miss (g y)

theorem is_bit (a : F) : a ≠ 2 ↔ a = 0 ∨ a = 1 := by revert a; decide

theorem slope_sign (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) : a = b ∨ a = -b := by
  revert a b; decide

/-- An edge in a direction ignored by h can cover at most half of h's
errors with errors of g, if g sees the direction. -/
theorem edge_sum (hi : i ∈ Y) (Q R : Finset ι → ℕ)
    (he : ∀ y ⊆ Y.erase i, Q y + Q (insert i y) ≤ R y + R (insert i y)) :
    ∑ y ∈ Y.powerset, Q y ≤ ∑ y ∈ Y.powerset, R y := by
  have h := sum_le_sum (s := (Y.erase i).powerset) (fun y hy => he y (mem_powerset.mp hy))
  rw [sum_add_distrib, sum_add_distrib, ← sum_powerset_insert (notMem_erase i Y),
    ← sum_powerset_insert (notMem_erase i Y), insert_erase hi] at h
  exact h

theorem square_sum (hi : i ∈ Y) (hj : j ∈ Y) (ne : i ≠ j) (Q R : Finset ι → ℕ)
    (he : ∀ y ⊆ (Y.erase i).erase j,
      (Q y + Q (insert i y)) + (Q (insert j y) + Q (insert i (insert j y))) ≤
      (R y + R (insert i y)) + (R (insert j y) + R (insert i (insert j y)))) :
    ∑ y ∈ Y.powerset, Q y ≤ ∑ y ∈ Y.powerset, R y := by
  have hj' : j ∈ Y.erase i := mem_erase.mpr ⟨ne.symm, hj⟩
  have h := edge_sum hj' (fun y => Q y + Q (insert i y)) (fun y => R y + R (insert i y)) he
  rw [sum_add_distrib, sum_add_distrib, ← sum_powerset_insert (notMem_erase i Y),
    ← sum_powerset_insert (notMem_erase i Y), insert_erase hi] at h
  exact h

/-- `E` can count extra extensions, so a failed prediction only asks
that `E` be positive there. -/
structure Fits (Y : Finset ι) (E : Finset ι → ℕ) (g : Finset ι → F) : Prop where
  linear : LinearForm g
  cover : ∀ y ⊆ Y, miss (g y) ≤ E y
  many : 2^Y.card ≤ 4 * misses Y g

variable {E : Finset ι → ℕ}

/-- A common cover of the errors. Along either direction there is too
little slack to hide even half of the other form's errors. -/
structure Tight (Y : Finset ι) (E : Finset ι → ℕ) (g h : Finset ι → F) : Prop where
  half : 2 * (∑ y ∈ Y.powerset, E y) < 2^Y.card
  left : 2 * (∑ y ∈ Y.powerset, E y) < 2 * misses Y g + misses Y h
  right : 2 * (∑ y ∈ Y.powerset, E y) < 2 * misses Y h + misses Y g

omit [DecidableEq ι] in
theorem Tight.swap (t : Tight Y E g h) : Tight Y E h g := ⟨t.half,t.right,t.left⟩

theorem Fits.same_support (hg : Fits Y E g) (hh : Fits Y E h)
    (few : Tight Y E g h) (hi : i ∈ Y)
    (hs : slope g i ≠ 0) : slope h i ≠ 0 := by
  intro hz
  have ht : 2 * misses Y g + misses Y h ≤ 2 * ∑ y ∈ Y.powerset, E y := by
    unfold misses
    rw [mul_sum, ← sum_add_distrib, mul_sum]
    apply edge_sum hi
    intro y hy
    obtain ⟨sy,ny⟩ := subset_erase.mp hy
    have si := insert_subset_iff.mpr ⟨hi,sy⟩
    have a := hg.cover y sy
    have b := hg.cover _ si
    have c := hh.cover y sy
    have d := hh.cover _ si
    rw [hh.linear.step ny, hz, add_zero] at d ⊢
    have line : miss (g y) + miss (g (insert i y)) ≤ 1 := by
      rw [hg.linear.step ny]
      exact (show ∀ u v : F, v ≠ 0 → miss u + miss (u+v) ≤ 1 by decide) _ _ hs
    have m : miss (h y) = 0 ∨ miss (h y) = 1 := by unfold miss; split <;> simp
    omega
  exact few.left.not_ge ht

private def joint (x z : F) : ℕ := max (miss x) (miss z)

private theorem square_count (x z a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    2 ≤ joint x z + joint (x+a) (z+a) + (joint (x+b) (z+ -b) +
      joint (x+b+a) (z+ -b+a)) := by
  revert x z a b
  decide

theorem Fits.parallel (hg : Fits Y E g) (hh : Fits Y E h)
    (few : Tight Y E g h)
    (hi : i ∈ Y) (hs : slope g i ≠ 0) (he : slope g i = slope h i) :
    ∀ j ∈ Y, slope g j = slope h j := by
  intro j hj
  by_contra hn
  have ne : i ≠ j := by rintro rfl; contradiction
  have sg : slope g j ≠ 0 := by
    intro hz
    exact (hh.same_support hg few.swap hj (by rw [hz] at hn; exact Ne.symm hn)) hz
  have sh : slope h j = -slope g j :=
    (slope_sign _ _ (hg.same_support hh few hj sg) sg).resolve_left (Ne.symm hn)
  have he' : (∑ _y ∈ Y.powerset, 1) ≤ ∑ y ∈ Y.powerset, 2 * E y := by
    apply square_sum hi hj ne
    intro y hy
    obtain ⟨hy',nj⟩ := subset_erase.mp hy
    obtain ⟨sy,ni⟩ := subset_erase.mp hy'
    have ni' : i ∉ insert j y := by simp [ne,ni]
    have cap (u) (su : u ⊆ Y) : joint (g u) (h u) ≤ E u :=
      max_le (hg.cover u su) (hh.cover u su)
    have sj := insert_subset_iff.mpr ⟨hj,sy⟩
    have a := cap y sy
    have b := cap _ (insert_subset_iff.mpr ⟨hi,sy⟩)
    have c := cap _ sj
    have d := cap _ (insert_subset_iff.mpr ⟨hi,sj⟩)
    rw [hg.linear.step ni, hh.linear.step ni, ← he] at b
    rw [hg.linear.step ni', hh.linear.step ni', ← he] at d
    rw [hg.linear.step nj, hh.linear.step nj, sh] at c d
    have := square_count (g y) (h y) _ _ hs sg
    omega
  rw [sum_const_nat (m := 1) (fun _ _ => rfl), card_powerset, ← mul_sum] at he'
  have := few.half
  omega

omit [DecidableEq ι] in
theorem Fits.meet (hg : Fits Y E g) (hh : Fits Y E h)
    (few : Tight Y E g h) :
    ∃ z ⊆ Y, g z = 2 ∧ h z = 2 := by
  by_contra! hne
  have he : misses Y g + misses Y h ≤ ∑ y ∈ Y.powerset, E y := by
    unfold misses
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro y hy
    have sy := mem_powerset.mp hy
    by_cases a : g y = 2
    · have h₀ : miss (h y) = 0 := ite_eq_right (hne y sy a)
      rw [h₀, add_zero]
      exact hg.cover y sy
    · have h₀ : miss (g y) = 0 := ite_eq_right a
      rw [h₀, zero_add]
      exact hh.cover y sy
  have := hg.many
  have := hh.many
  have := few.half
  omega

/-- Under the common error budget, all genuine third-value predictors
become identical after independently complementing outputs. -/
theorem Fits.align (hg : Fits Y E g) (hh : Fits Y E h)
    (few : Tight Y E g h) :
    (∀ y ⊆ Y, g y = h y) ∨ (∀ y ⊆ Y, g y = 1 - h y) := by
  obtain ⟨z,hz,gz,hz'⟩ := hg.meet hh few
  by_cases hs : ∃ i ∈ Y, slope g i ≠ 0 ∧ slope g i = slope h i
  · obtain ⟨i,hi,hn,he⟩ := hs
    have equal {u : Finset ι} (hu : u ⊆ Y) := hg.linear.congr_on hh.linear (hg.parallel hh few hi hn he) hu
    left
    intro y hy
    apply sub_eq_zero.mp
    rw [equal hy, ← equal hz, gz, hz', sub_self]
  · have neg (j) (hj : j ∈ Y) : slope g j = -slope h j := by
      by_cases hj₀ : slope g j = 0
      · have : slope h j = 0 := by
          by_contra h₀
          exact (hh.same_support hg few.swap hj h₀) hj₀
        rw [hj₀, this, neg_zero]
      exact (slope_sign _ _ hj₀ (hg.same_support hh few hj hj₀)).resolve_left
        (fun e => hs ⟨j,hj,hj₀,e⟩)
    have sum (u) (hu : u ⊆ Y) : g u + h u = g ∅ + h ∅ := by
      rw [hg.linear.expand u, hh.linear.expand u, sum_congr rfl (fun j hj => neg j (hu hj)),
        sum_neg_distrib]
      ring
    right
    intro y hy
    apply eq_sub_iff_add_eq.mpr
    rw [sum y hy, ← sum z hz, gz, hz']
    decide

/-- The uniform three-eighths threshold, or less slack if the actual
sizes of the two error sets are known. -/
theorem Fits.align_small (hg : Fits Y E g) (hh : Fits Y E h)
    (few : 8 * (∑ y ∈ Y.powerset, E y) < 3 * 2^Y.card) :
    (∀ y ⊆ Y, g y = h y) ∨ (∀ y ⊆ Y, g y = 1 - h y) := by
  have := hg.many
  have := hh.many
  exact hg.align hh (by constructor <;> omega)

theorem Fits.align_equal (hg : Fits Y E g) (hh : Fits Y E h)
    (few : 2 * (∑ y ∈ Y.powerset, E y) < 2^Y.card)
    (eqg : misses Y g = ∑ y ∈ Y.powerset, E y)
    (eqh : misses Y h = ∑ y ∈ Y.powerset, E y) :
    (∀ y ⊆ Y, g y = h y) ∨ (∀ y ⊆ Y, g y = 1 - h y) :=
  hg.align hh (by have := hg.many; constructor <;> omega)

/-- Read either a coordinate or the constant zero, with optional inversion. -/
def flip (b : Bool) (x : F) : F := if b then 1-x else x

@[simp] theorem flip_twice (b : Bool) (x : F) : flip b (flip b x) = x := by
  cases b <;> simp [flip]

def read (r : Option ι) (y : Finset ι) : F :=
  match r with
  | none => 0
  | some i => bit F i y

private theorem orient_pair (u v : F) (hu : u ≠ 2) (hv : v ≠ 2) (hn : u ≠ v) :
    ∃ b, flip b u = 0 ∧ flip b v = 1 := by revert u v; decide

/-- An affine map that is always a bit on the given cube is a literal
or a constant. -/
theorem LinearForm.literal (hg : LinearForm g) (good : ∀ y ⊆ Y, g y ≠ 2) :
    ∃ (r : Option ι) (b : Bool), (∀ i, r = some i → i ∈ Y) ∧
      ∀ y ⊆ Y, flip b (g y) = read r y := by
  by_cases hn : ∃ i ∈ Y, slope g i ≠ 0
  · obtain ⟨i,hi,hs⟩ := hn
    have si := singleton_subset_iff.mpr hi
    have eq (j) (hj : j ∈ Y) (ne : j ≠ i) : slope g j = 0 := by
      by_contra ht
      have cube : ∀ x a b : F, a ≠ 0 → b ≠ 0 → x ≠ 2 → x+a ≠ 2 →
          x+b ≠ 2 → x+a+b = 2 := by decide
      have ai := good {i} si
      have aj := good {j} (singleton_subset_iff.mpr hj)
      have aij := good (insert j {i}) (insert_subset_iff.mpr ⟨hj,si⟩)
      rw [hg.step (show j ∉ ({i} : Finset ι) by simp [ne])] at aij
      have h₁ : g {i} = g ∅ + slope g i := hg.step (notMem_empty _)
      have h₂ : g {j} = g ∅ + slope g j := hg.step (notMem_empty _)
      rw [h₁] at aij ai
      rw [h₂] at aj
      exact aij (cube _ _ _ hs ht (good ∅ (empty_subset _)) ai aj)
    have ne : g ∅ ≠ g {i} := by intro e; exact hs (sub_eq_zero.mpr e.symm)
    obtain ⟨b,h₀,h₁⟩ := orient_pair _ _ (good ∅ (empty_subset _)) (good {i} si) ne
    refine ⟨some i,b,?_,?_⟩
    · intro j he; cases he; exact hi
    intro y hy
    rw [hg.expand y]
    by_cases hi' : i ∈ y
    · rw [sum_eq_single_of_mem i hi' (fun j hj => eq j (hy hj))]
      have step : g {i} = g ∅ + slope g i := hg.step (notMem_empty _)
      rw [← step,h₁]
      simp [read,WitnessRigidity.bit,hi']
    · rw [sum_eq_zero (fun j hj => eq j (hy hj) (by rintro rfl; contradiction)), add_zero,h₀]
      simp [read,WitnessRigidity.bit,hi']
  · push Not at hn
    obtain ⟨b,hb⟩ : ∃ b, flip b (g ∅) = 0 := by
      rcases (is_bit _).mp (good ∅ (empty_subset _)) with e|e
      · exact ⟨false,e⟩
      · exact ⟨true,by simp [flip,e]⟩
    refine ⟨none,b,by simp,?_⟩
    intro y hy
    rw [hg.expand y, sum_eq_zero (fun j hj => hn j (hy hj)), add_zero]
    exact hb

end Mettapedia.Combinatorics.WitnessRigidity
