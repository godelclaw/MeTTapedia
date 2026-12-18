import Mettapedia.QuantumTheory.YangMills.StrongCouplingTransferGap
import Mettapedia.QuantumTheory.YangMills.WilsonReflectionPositivity
import Mettapedia.QuantumTheory.YangMills.CenteredConnectors

/-!
# Counting sign twists in four choices of time

The six labels are bits on the unoriented pairs of coordinate axes.
In any frame three bits specify temporal seams and three specify a
spatial twist. We count the frames in which all spatial bits vanish,
with a correction from the alternating character.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.TwistPlanes
open CenteredConnectors
open StrongCouplingCrossing (Plane)
open StrongCouplingTransferGap.WilsonFinite (planeEquiv)
open WilsonReflectionPositivity.Lattice.Frame (planeMap)

abbrev Bit := ZMod 2
abbrev Electric := Fin 3 → Bit
abbrev Magnetic := Plane 3 → Bit
abbrev Label := Plane 4 → Bit

theorem electric_card : Fintype.card Electric = 8 := by
  simp [Electric, Bit, ZMod.card]

def perm (r : Equiv.Perm Axis) : Equiv.Perm (Plane 4) :=
  WilsonReflectionPositivity.Lattice.Frame.planeEquiv (d := 3) r

def orient (i : Axis) := (planeEquiv 3).trans (perm (Equiv.swap 0 i))

def join (i : Axis) : (Magnetic × Electric) ≃ Label :=
  ((Equiv.prodComm _ _).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm).trans
    (Equiv.arrowCongr (orient i) (Equiv.refl _))

theorem temporal (i : Axis) (m : Magnetic) (h : Electric) (j : Fin 3) :
    join i (m,h) (orient i (.inl j)) = h j := by simp [join]

theorem spatial (i : Axis) (m : Magnetic) (h : Electric) (p : Plane 3) :
    join i (m,h) (orient i (.inr p)) = m p := by simp [join]

@[simp] theorem trivial (i : Axis) : join i (0,0) = 0 := by
  funext p
  obtain ⟨j,rfl⟩ := (orient i).surjective p
  cases j <;> simp [temporal,spatial]

def Touches (i : Axis) (p : Plane 4) : Prop := p.1.1 = i ∨ p.1.2 = i

theorem touches_perm (p : Plane 4) (r : Equiv.Perm Axis) (i : Axis) :
    Touches (r i) (perm r p) ↔ Touches i p := by
  change Touches (r i) (planeMap r p) ↔ _
  unfold planeMap
  split <;> simp [Touches, or_comm]

theorem touches_temporal (i : Axis) (j : Fin 3) :
    Touches i (orient i (.inl j)) := by
  simpa [orient] using (touches_perm (planeEquiv 3 (.inl j)) (Equiv.swap 0 i) 0).mpr
    (Or.inl rfl)

theorem avoids_spatial (i : Axis) (p : Plane 3) :
    ¬Touches i (orient i (.inr p)) := by
  have hn : ¬Touches 0 (planeEquiv 3 (.inr p)) :=
    not_or.mpr ⟨Fin.succ_ne_zero _, Fin.succ_ne_zero _⟩
  simpa [orient] using mt (touches_perm (planeEquiv 3 (.inr p)) (Equiv.swap 0 i) 0).mp hn

def Star (i : Axis) (w : Label) : Prop := ∀ p : Plane 4, w p ≠ 0 → Touches i p

theorem star_iff (i : Axis) (m : Magnetic) (h : Electric) :
    Star i (join i (m,h)) ↔ m = 0 := by
  constructor
  · intro hs
    funext p
    by_contra hp
    exact avoids_spatial i p (hs _ (by rwa [spatial]))
  · rintro rfl p hp
    obtain ⟨j,rfl⟩ := (orient i).surjective p
    cases j with
    | inl l => exact touches_temporal i l
    | inr l => simp [spatial] at hp

def sign (x : Bit) : ℝ := if x = 0 then 1 else -1

theorem bit_cases (x : Bit) : x = 0 ∨ x = 1 := by revert x; decide

theorem sign_add (x y : Bit) : sign (x+y) = sign x * sign y := by
  rcases bit_cases x with rfl|rfl <;> rcases bit_cases y with rfl|rfl <;>
    simp [sign, show (1+1 : Bit) = 0 by decide]

def character (h : Electric) := ∏ j, sign (h j)

theorem character_add (g h : Electric) : character (g+h) = character g * character h := by
  simp [character,sign_add,prod_mul_distrib]

@[simp] theorem character_zero : character 0 = 1 := by simp [character,sign]

def parity (w : Label) := ∏ p, sign (w p)

theorem parity_le (w : Label) : parity w ≤ 1 := by
  have hh : |parity w| = 1 := by simp [parity, Finset.abs_prod,sign, apply_ite abs]
  exact (le_abs_self _).trans_eq hh

theorem parity_join (i : Axis) (h : Electric) : parity (join i (0,h)) = character h := by
  unfold parity
  rw [← Equiv.prod_comp (orient i), Fintype.prod_sum_type]
  simp [temporal,spatial,character,sign]

def times (w : Label) := univ.filter (fun i : Axis => Star i w)

theorem times_card {w : Label} (hw : w ≠ 0) : #(times w) ≤ 2 := by
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hw
  have hs : times w ⊆ {p.1.1,p.1.2} := by
    intro i hi
    have ht := (mem_filter.mp hi).2 p hp
    simpa [Touches, eq_comm] using ht
  exact (card_le_card hs).trans (by simpa using card_insert_le p.1.1 {p.1.2})

private theorem pair_unique {i j : Axis} {p q : Plane 4} (h : i ≠ j)
    (hi : Touches i p) (hj : Touches j p) (ki : Touches i q) (kj : Touches j q) : p = q := by
  have hp := p.2
  have hq := q.2
  unfold Touches at *
  unfold Axis at *
  apply Subtype.ext
  apply Prod.ext <;> omega

theorem parity_of_two {w : Label} (hw : w ≠ 0) (hh : 1 < #(times w)) :
    parity w = -1 := by
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hh
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hw
  have hs (q : Plane 4) (hq : w q ≠ 0) : q = p :=
    pair_unique hij ((mem_filter.mp hi).2 q hq) ((mem_filter.mp hj).2 q hq)
      ((mem_filter.mp hi).2 p hp) ((mem_filter.mp hj).2 p hp)
  unfold parity
  rw [prod_eq_single p]
  · exact ite_eq_right hp
  · intro q _ hq
    exact ite_eq_left (by by_contra hn; exact hq (hs q hn))
  · simp

/-- The factor 3 is supplemented by one alternating sign. The empty
label has weight 16, and every other label has weight at most four. -/
theorem multiplicity (w : Label) :
    (#(times w) : ℝ) * (3 + parity w) ≤ 4 + if w = 0 then 12 else 0 := by
  by_cases hw : w = 0
  · subst w
    have hc : times 0 = univ := by ext; simp [times,Star]
    simp [hc,parity,sign,Axis]
    norm_num
  rw [ite_eq_right hw,add_zero]
  rcases le_or_gt #(times w) 1 with h|h
  · have hh : (#(times w) : ℝ) ≤ 1 := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left (parity_le w) (Nat.cast_nonneg (α := ℝ) #(times w))]
  · have hh : (#(times w) : ℝ) ≤ 2 := by exact_mod_cast times_card hw
    rw [parity_of_two hw h]
    linarith

theorem sum_star (i : Axis) (f : Label → ℝ) :
    (∑ w, if Star i w then f w else 0) = ∑ h : Electric, f (join i (0,h)) := by
  rw [← Equiv.sum_comp (join i), Fintype.sum_prod_type]
  simp [star_iff]

theorem sum_times (f : Label → ℝ) :
    ∑ i : Axis, ∑ h : Electric, f (join i (0,h)) =
      ∑ w, (#(times w) : ℝ) * f w := by
  simp_rw [← sum_star]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_filter,sum_const,nsmul_eq_mul]
  rfl

/-- Sum over the spatial labels and project the temporal bits. -/
def gauged (f : Label → ℝ) := (∑ w, f w) / 8

def neutral (f : Label → ℝ) (i : Axis) := (∑ h, f (join i (0,h))) / 8

theorem gauged_eq (f : Label → ℝ) (i : Axis) :
    gauged f = ∑ m, (∑ h, f (join i (m,h))) / 8 := by
  rw [gauged, ← Equiv.sum_comp (join i), Fintype.sum_prod_type, sum_div]

/-- Joint upper bound using only the values at one shape. -/
theorem count {f : Label → ℝ} (hf : ∀ w, 0 ≤ f w)
    (hs : ∀ i, 0 ≤ ∑ h, character h * f (join i (0,h))) :
    24 * ∑ i, neutral f i ≤ 12 * f 0 + 32 * gauged f := by
  have hb (i : Axis) : 24 * neutral f i ≤
      ∑ h, (3 + parity (join i (0,h))) * f (join i (0,h)) := by
    simp_rw [neutral,parity_join,add_mul,sum_add_distrib,← mul_sum]
    linarith [hs i]
  have hu := sum_le_sum (s := univ) (fun i _ => hb i)
  rw [← mul_sum,sum_times (fun w => (3 + parity w) * f w)] at hu
  refine hu.trans ?_
  have hh := sum_le_sum (s := univ) (fun w _ => mul_le_mul_of_nonneg_right
    (multiplicity w) (hf w))
  simp_rw [mul_assoc,add_mul,ite_mul,zero_mul, sum_add_distrib, ← mul_sum] at hh
  simp only [sum_ite_eq', mem_univ, ite_true] at hh
  simp_rw [gauged,add_mul]
  linarith

theorem count_nonempty {f : Label → ℝ} (hf : ∀ w, 0 ≤ f w) :
    4 * ∑ i, neutral f i ≤ f 0 + 8 * gauged f := by
  have hb (w : Label) : (#(times w) : ℝ) ≤ 2 + if w = 0 then 2 else 0 := by
    split
    · simpa [Axis,show (2:ℝ)+2=4 by norm_num] using
        (show (#(times w) : ℝ) ≤ Fintype.card Axis by exact_mod_cast card_le_univ (times w))
    · rw [add_zero]
      exact_mod_cast times_card (by assumption)
  have he := sum_le_sum (s := univ) (fun w _ => mul_le_mul_of_nonneg_right (hb w) (hf w))
  simp_rw [add_mul,ite_mul,zero_mul,sum_add_distrib,← mul_sum] at he
  simp only [sum_ite_eq',mem_univ,ite_true] at he
  simp_rw [neutral,← sum_div,sum_times,gauged]
  linarith

end Mettapedia.QuantumTheory.YangMills.TwistPlanes
