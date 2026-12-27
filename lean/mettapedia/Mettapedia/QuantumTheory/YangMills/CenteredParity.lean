import Mettapedia.Analysis.BipartiteRotations
import Mettapedia.QuantumTheory.YangMills.CenteredStar

/-!
# Resetting adjacent stars at elementary side three

This is the sign problem on a bipartite graph with eight directions
per vertex. Both endpoints may have negative arrows. The sign of
the next field is arbitrary. Neither the cost nor the comparison
uses a positive lower bound for the next field's own discrepancy.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.CenteredStar.Parity

open Analysis.BipartiteRotations

variable {R : Type*} [Fintype R]

/-- An edge in each direction and no multiplicity, with sign on that edge. -/
structure Row (w : R → ℝ) (d : R → Index) : Prop where
  sign : ∀ j, w j ≠ 0 → w j = 1 ∨ w j = -1
  directions : ∀ a, ∃! j, w j ≠ 0 ∧ d j = a

variable {w : R → ℝ} {d : R → Index}

theorem Row.sum (h : Row w d) (f : R → ℝ) (hf : ∀ j, w j = 0 → f j = 0) :
    ∃ r : Index → R, (∀ a, w (r a) ≠ 0) ∧ (∀ a, d (r a) = a) ∧
      ∑ j, f j = ∑ a, f (r a) := by
  have he (a : Index) : ∃ j, (w j ≠ 0 ∧ d j = a) ∧
      ∀ l, (w l ≠ 0 ∧ d l = a) → l = j := h.directions a
  choose r hr hu using he
  refine ⟨r,fun a => (hr a).1,fun a => (hr a).2,?_⟩
  have hi : Function.Injective r := Function.LeftInverse.injective (g := d) (fun a => (hr a).2)
  rw [← sum_image hi.injOn]
  symm
  apply sum_subset (subset_univ _)
  intro j _ hj
  apply hf
  by_contra hn
  exact hj (mem_image.mpr ⟨d j,mem_univ _,(hu _ j ⟨hn,rfl⟩).symm⟩)

theorem Row.mass (h : Row w d) : ∑ j, |w j| = 8 := by
  obtain ⟨r,hr,_,he⟩ := h.sum (fun j => |w j|) (fun j hj => by simp [hj])
  have ht (a : Index) : |w (r a)| = 1 := by rcases h.sign _ (hr a) with ha|ha <;> simp [ha]
  simp [he,ht,Index]

theorem Row.square (h : Row w d) : ∑ j, w j ^ 2 = 8 := by
  have ht (j : R) : w j ^ 2 = |w j| := by
    by_cases hz : w j = 0
    · simp [hz]
    rcases h.sign _ hz with ha|ha <;> simp [ha]
  simp_rw [ht]
  exact h.mass

theorem Row.even (h : Row w d) :
    (∑ j, w j) = 0 ∨ (∑ j, w j) ≤ -2 ∨ 2 ≤ ∑ j, w j := by
  let S := univ.filter (fun j => w j = -1)
  have he (j : R) : w j = |w j| - if w j = -1 then 2 else 0 := by
    by_cases hz : w j = 0
    · norm_num [hz]
    rcases h.sign _ hz with ha|ha <;> norm_num [ha]
  have hs : (∑ j, w j) = 8 - (S.card:ℝ) * 2 := by
    calc
      _ = ∑ j, (|w j| - if w j = -1 then 2 else 0) := sum_congr rfl fun j _ => he j
      _ = _ := by
        rw [sum_sub_distrib,h.mass,←sum_filter,sum_const,nsmul_eq_mul]
  rcases Nat.lt_trichotomy S.card 4 with hl|hl|hl
  · have hh : (S.card:ℝ) ≤ 3 := by exact_mod_cast (show S.card ≤ 3 by omega)
    exact Or.inr (Or.inr (by linarith))
  · left; norm_num [hs,hl]
  have hh : (5:ℝ) ≤ S.card := by exact_mod_cast (show 5 ≤ S.card by omega)
  exact Or.inr (Or.inl (by linarith))

def amount (a z : Index) : ℝ :=
  (10 + (if z = a then 2 else 0) - (if z = opp a then 1 else 0)) / 81

def load (S : Finset Index) (z : Index) : ℝ := ∑ a ∈ S, amount a z

def charge (S : Finset Index) (z : Index) (u : ℝ) :=
  if u = 0 then 0 else 2 * load S z * (1-u)

theorem Row.price (h : Row w d) (a : Index) :
    (∑ j, if w j = 0 then 0 else 2 * amount a (d j) * (1-w j))
      ≤ 2 - 2/81 * (10 * (∑ j, w j) - 3) := by
  obtain ⟨r,hr,hd,he⟩ := h.sum (fun j => if w j = 0 then 0 else
    2 * amount a (d j) * (1-w j)) (fun j hj => by simp [hj])
  have hw : (∑ j, w j) = ∑ z, w (r z) := by
    have hi : Function.Injective r := Function.LeftInverse.injective (g := d) hd
    rw [← sum_image hi.injOn]
    symm
    apply sum_subset (subset_univ _)
    intro j _ hj
    by_contra hn
    have hh := (h.directions (d j)).unique ⟨hr _,hd _⟩ ⟨hn,rfl⟩
    exact hj (mem_image.mpr ⟨d j,mem_univ _,hh⟩)
  rw [he,hw]
  have hc : Fintype.card Index = 8 := rfl
  have hp (z : Index) :
      2 * amount a z * (1-w (r z)) =
        ((20/81 - 20/81*w (r z)) + (if z = a then 4/81*(1-w (r z)) else 0))
            - (if z = opp a then 2/81*(1-w (r z)) else 0) := by
    unfold amount
    split_ifs <;> ring
  simp only [hr,ite_false,hd,hp,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,
    hc,nsmul_eq_mul,Nat.cast_ofNat,sum_ite_eq',mem_univ,ite_true,← mul_sum]
  rcases h.sign _ (hr a) with h1|h1 <;> rcases h.sign _ (hr (opp a)) with h2|h2 <;> linarith

theorem toll (m t : ℝ) (hm : 1 ≤ m) (hm' : m ≤ 3) (ht : t = 0 ∨ t ≤ -2 ∨ 2 ≤ t) :
    1/36 ≤ m * (2/81 * (10*t-3)) + gain 8 t 8 := by
  rcases ht with h|h|h
  · subst t
    norm_num [gain]
    linarith
  · rw [gain,max_eq_left (by linarith : 0 ≤ -t),ite_eq_right (by linarith : t ≠ 0)]
    nlinarith
  rw [gain,max_eq_right (by linarith : -t ≤ 0),ite_eq_right (by linarith : t ≠ 0)]
  nlinarith

theorem Row.bound (h : Row w d) (S : Finset Index) (hs : S.card ≤ 3) :
    (∑ j, charge S (d j) (w j)) + S.card/108 ≤
      2 * (S.card:ℝ) + (if S.Nonempty then gain 8 (∑ j, w j) (∑ j, w j^2) else 0) := by
  by_cases hn : S.Nonempty
  · have he (j : R) : charge S (d j) (w j) =
        ∑ a ∈ S, if w j = 0 then 0 else 2 * amount a (d j) * (1-w j) := by
      by_cases hj : w j = 0
      · simp [hj,charge]
      simp only [charge,load,hj,ite_false,mul_sum,sum_mul]
    have hb := sum_le_sum (s := S) (fun a _ => h.price a)
    rw [sum_const,nsmul_eq_mul] at hb
    simp_rw [he]
    rw [sum_comm,ite_eq_left hn,h.square]
    have h1 : (1:ℝ) ≤ S.card := by exact_mod_cast hn.card_pos
    have h2 : (S.card:ℝ) ≤ 3 := by exact_mod_cast hs
    linarith only [h2,hb,toll _ _ h1 h2 h.even]
  rw [not_nonempty_iff_eq_empty.mp hn]
  simp [charge,load]


def arm (S : Finset Index) (a : Index) : ℝ := if a ∈ S then -1 else 1

def commonMass (z a : Index) : ℝ :=
  (10 - (if z = a then 1 else 0) - (if z = opp a then 1 else 0)) / 81

/-- The nonaxial translates read the same initial direction at both ends.
The three axial translates all give the straight word. -/
def mean (S T : Finset Index) (z : Index) :=
  (∑ a, commonMass z a * (arm S a * arm T a)) + 3/81 * (arm S z * arm T (opp z))

theorem common_total (z : Index) : (∑ a, commonMass z a) + 3/81 = 1 := by
  have he (a : Index) : z = opp a ↔ opp z = a := by
    constructor <;> rintro rfl <;> simp
  simp only [commonMass,he,div_eq_mul_inv,←sum_mul,sum_sub_distrib,sum_const,
    card_univ,nsmul_eq_mul,Index,Fintype.card_fin,sum_ite_eq,mem_univ,ite_true]
  norm_num

theorem distribute (S : Finset Index) (z : Index) :
    (∑ a, commonMass z a * (1-arm S a)) + 3/81 * (1-arm S z) = 2*load S z := by
  have he (a : Index) : commonMass z a * (1-arm S a) =
      (if a ∈ S then 2 * amount a z else 0) -
        (if a = z then 3/81 * (1-arm S a) else 0) := by
    by_cases h : a = z
    · subst a
      unfold arm commonMass amount
      split_ifs <;> ring
    simp only [ite_eq_right h,commonMass,amount,ite_eq_right (Ne.symm h),arm]
    split_ifs <;> ring
  simp_rw [he]
  simp [sum_sub_distrib,load,mul_sum]

private lemma union (S T : Finset Index) (a b : Index) :
    1-arm S a * arm T b ≤ (1-arm S a)+(1-arm T b) := by
  unfold arm
  split_ifs <;> norm_num

theorem row_upper (S T : Finset Index) (z : Index) :
    1-mean S T z ≤ 2*load S z + 2*load T (opp z) := by
  rw [← distribute,←distribute]
  have hw (a : Index) : commonMass (opp z) a = commonMass z a := by
    have hu : opp z = a ↔ z = opp a := by constructor <;> rintro rfl <;> simp
    simp only [commonMass,opp.injective.eq_iff,hu]
    ring
  simp_rw [hw]
  have hm := sum_le_sum (s := univ) (fun a _ => mul_le_mul_of_nonneg_left (union S T a a)
    (show 0 ≤ commonMass z a from by unfold commonMass; split_ifs <;> norm_num))
  simp only [mul_add,sum_add_distrib] at hm
  have he : (∑ i, commonMass z i * (1-arm S i * arm T i)) =
      (∑ i, commonMass z i) - ∑ i, commonMass z i * (arm S i * arm T i) := by
    simp only [mul_sub,mul_one,sum_sub_distrib]
  rw [he] at hm
  unfold mean
  linarith only [hm,common_total z,union S T z (opp z)]

/-- Change from the actual cost on the row to the cost at the identity input. -/
def difference (S T : Finset Index) (z : Index) (u : ℝ) :=
  if u = 0 then 0 else (1-u) - (|mean S T z| - mean S T z * u)

theorem difference_le (S T : Finset Index) (z : Index) {u : ℝ} (hu : u ≤ 1) :
    difference S T z u ≤ charge S z u + charge T (opp z) u := by
  by_cases hz : u = 0
  · simp [difference,charge,hz]
  simp only [difference,charge,ite_eq_right hz]
  linarith only [mul_le_mul_of_nonneg_right (row_upper S T z) (sub_nonneg.mpr hu),
    le_abs_self (mean S T z)]


variable {L : Type*} [Fintype L]

def active (S : L → Finset Index) := univ.filter (fun i => (S i).Nonempty)

def mass (S : L → Finset Index) : ℝ := ∑ i, ((S i).card:ℝ)

theorem side_bound (A : L → R → ℝ) (c : L → R → Index) (S : L → Finset Index)
    (h : ∀ i, Row (A i) (c i)) (hs : ∀ i, (S i).card ≤ 3) :
    (∑ i, ∑ j, charge (S i) (c i j) (A i j)) + mass S/108 ≤
      2 * mass S + credit A 8 (active S) := by
  have he := sum_le_sum (s := univ) (fun i _ => (h i).bound (S i) (hs i))
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←sum_filter] at he
  simp only [div_eq_mul_inv,←sum_mul] at he
  simpa only [mass,credit,active,div_eq_mul_inv] using he

/-- Incoming cost for signs and change of the outgoing cost after resetting
all negative arrows and rotating the observation by planar unit spins. -/
def saving (A : L → R → ℝ) (c : L → R → Index)
    (S : L → Finset Index) (T : R → Finset Index)
    (s t : ℝ) (x : L → ℂ) (y : R → ℂ) :=
  s * (2 * (mass S + mass T)) +
    t * (payoff A x y - (∑ i, ∑ j, A i j) -
       ∑ i, ∑ j, difference (S i) (T j) (c i j) (A i j))

/-- The gauge is supported on the affected vertices and their neighbors.
Each edge is indexed from its left endpoint, with the opposite label at
the other endpoint. Unused matrix entries have weight zero. -/
theorem reset (A : L → R → ℝ) (c : L → R → Index)
    (S : L → Finset Index) (T : R → Finset Index)
    (hl : ∀ i, Row (A i) (c i))
    (hr : ∀ j, Row (fun i => A i j) (fun i => opp (c i j)))
    (hs : ∀ i, (S i).card ≤ 3) (ht : ∀ j, (T j).card ≤ 3)
    {s t : ℝ} (ht0 : 0 ≤ t) (hst : t ≤ s) :
    ∃ (x : L → ℂ) (y : R → ℂ), (∀ i, ‖x i‖ = 1) ∧ (∀ j, ‖y j‖ = 1) ∧
      (∀ i, i ∉ active S → (∀ j ∈ active T, A i j = 0) → x i = 1) ∧
      (∀ j, j ∉ active T → (∀ i ∈ active S, A i j = 0) → y j = 1) ∧
      s * (mass S + mass T) / 108 ≤ saving A c S T s t x y := by
  obtain ⟨x,y,hx,hy,hx0,hy0,hp⟩ := rotate A (by norm_num : (0:ℝ) < 8)
    (fun i => (hl i).mass.le) (fun j => (hr j).mass.le) (active S) (active T)
  refine ⟨x,y,hx,hy,hx0,hy0,?_⟩
  have ha (i : L) (j : R) : A i j ≤ 1 := by
    by_cases hz : A i j = 0
    · simp [hz]
    rcases (hl i).sign j hz with ha|ha <;> simp [ha]
  have hu := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => difference_le (S i) (T j) (c i j) (ha i j)))
  simp only [sum_add_distrib] at hu
  have h1 := side_bound A c S hl hs
  have h2 := side_bound (fun j i => A i j) (fun j i => opp (c i j)) T hr ht
  rw [sum_comm] at h2
  have he : (mass S + mass T)/108 ≤ saving A c S T 1 1 x y := by
    unfold saving
    linarith only [hu,h1,h2,hp]
  have h0 : 0 ≤ mass S + mass T := by unfold mass; positivity
  unfold saving at he ⊢
  linarith only [mul_le_mul_of_nonneg_left he ht0,
    mul_nonneg (sub_nonneg.mpr hst) h0]

end Mettapedia.QuantumTheory.YangMills.CenteredStar.Parity
