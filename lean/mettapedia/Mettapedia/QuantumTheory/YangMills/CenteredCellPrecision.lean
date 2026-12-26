import Mettapedia.QuantumTheory.YangMills.CenteredCellCost

/-!
# Propagation through the internal fields of a centered block

A fixed group of elementary integrations uses every intermediate
kernel cost. The terminal retained field is arbitrary. In the bound
for the eliminated fields one may omit all the fine plaquettes
carrying plaquette data of the terminal field.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge

open CenteredConnectors CenteredWords CenteredTileBound CenteredTileBound.Exchange
open SU2WilsonBlockPilot (SU2)

variable {n : Axis → ℕ} {k : ℕ}

theorem face_change (U W : Field (Box n) SU2) (x : Box n) (i j : Axis) :
    front W x i j ≤ front U x i j +
      ((gap (U (x,i)) (W (x,i)) + gap (U (x+unit n i,j)) (W (x+unit n i,j))) +
       (gap (U (x,j)) (W (x,j)) + gap (U (x+unit n j,i)) (W (x+unit n j,i)))) := by
  rw [two_paths,two_paths]
  let a (F : Field (Box n) SU2) (i j : Axis) := F (x,i) * F (x+unit n i,j)
  have he := triangle (a W i j) (a U i j) (a W j i)
  rw [symm (a W i j) (a U i j)] at he
  have ha := triangle (a U i j) (a U j i) (a W j i)
  have hb (i j) : gap (a U i j) (a W i j) ≤
      gap (U (x,i)) (W (x,i)) + gap (U (x+unit n i,j)) (W (x+unit n i,j)) :=
    gap_mul _ _ _ _
  unfold a at *
  linarith only [he,ha,hb i j,hb j i]

def stripCost (U W : Field (Box n) SU2) (x : Box n) (i j : Axis) :=
  gap (U (x,i)) (W (x,i))^2 + gap (U (x+unit n j,i)) (W (x+unit n j,i))^2

theorem charge_change (S : Mask n) (U W : Field (Box n) SU2) (x : Box n) (i j : Axis) :
    charge S W x i j ≤ 2 * charge S U x i j +
      8 * (stripCost U W x i j + stripCost U W x j i) := by
  rw [charge,charge,stripCost,stripCost]
  split
  · have h := pair_square (front_nn _ _ _ _) (face_change U W x i j)
    generalize gap (U (x,i)) (W (x,i)) = a,
      gap (U (x+unit n i,j)) (W (x+unit n i,j)) = b,
      gap (U (x,j)) (W (x,j)) = c,
      gap (U (x+unit n j,i)) (W (x+unit n j,i)) = d at *
    nlinarith only [h,sq_nonneg (a-b),sq_nonneg (c-d),sq_nonneg ((a+b)-(c+d))]
  · positivity

variable [∀ i, NeZero (n i)]

theorem strip_sum (U W : Field (Box n) SU2) :
    ∑ x, ∑ i, ∑ j, stripCost U W x i j = 8 * mass U W := by
  rw [sum_comm,mass,sum_comm (s := (univ : Finset (Box n))),mul_sum]
  exact sum_congr rfl fun i _ => shifted_sum (fun x => gap (U (x,i)) (W (x,i))^2)

theorem energy_change (S : Mask n) (U W : Field (Box n) SU2) :
    energy S W ≤ 2 * energy S U + 128 * mass U W := by
  refine le_trans (sum_le_sum fun x _ => sum_le_sum fun i _ => sum_le_sum fun j _ =>
    charge_change S U W x i j) ?_
  have h : ∑ x, ∑ i, ∑ j, stripCost U W x j i = 8 * mass U W :=
    (sum_congr rfl fun x _ => sum_comm).trans (strip_sum U W)
  simp only [sum_add_distrib,← mul_sum,h,strip_sum,energy]
  exact le_of_eq (by ring)

theorem mass_triangle (U W R : Field (Box n) SU2) :
    mass U R ≤ 2 * mass U W + 2 * mass W R := by
  unfold mass
  simp only [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun x _ => sum_le_sum fun i _ =>
    pair_square (norm_nonneg _) (triangle _ (W (x,i)) _)


def localPrice (k : ℕ) := 2 + cellPrice k

def energyPrice (k : ℕ) := 2 + 128 * (2*(k:ℝ)+1) * localPrice k

def groupPrice (k : ℕ) :=
  2 * (2*(k:ℝ)+1)^3 * localPrice k + (1 + 2 * (2*(k:ℝ)+1)^3) * energyPrice k

theorem localPrice_nn (k : ℕ) : 0 ≤ localPrice k := by
  unfold localPrice cellPrice
  positivity

theorem energyPrice_one (k : ℕ) : 1 ≤ energyPrice k := by
  have := localPrice_nn k
  unfold energyPrice
  exact le_add_of_le_of_nonneg (by norm_num) (by positivity)

theorem groupPrice_one (k : ℕ) : 1 ≤ groupPrice k := by
  have := localPrice_nn k
  exact le_add_of_nonneg_of_le (by positivity) (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (by positivity)) (energyPrice_one k))

variable {r : Box n → Rank} {U : Field (Box (dilate k n)) SU2}

theorem Rooted.budget (hr : Rooted k r U) (S : Mask n) (V : Field (Box n) SU2) :
    mass U (copy k V) ≤ (2*(k:ℝ)+1)^3 * localPrice k *
      (energy (liftMask k S) U + linkNoise U V univ) := by
  have hc : 0 ≤ cellPrice k := by unfold cellPrice; positivity
  have he := energy_nn (liftMask k S) U
  have hn := linkNoise_nn univ V U
  refine (hr.mass_bound S V).trans ?_
  rw [mul_assoc,localPrice]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [he,mul_nonneg hc hn]) (by positivity)

theorem Rooted.energy_step (hr : Rooted k r U) (S : Mask n) (V : Field (Box n) SU2) :
    energy S V ≤ energyPrice k * (energy (liftMask k S) U + linkNoise U V univ) := by
  have h := energy_change (liftMask k S) U (copy k V)
  rw [scale_energy] at h
  have he := energy_nn (liftMask k S) U
  have hn := linkNoise_nn univ V U
  have hh : 1 ≤ (2*(k:ℝ)+1)^2 := one_le_pow₀ (le_add_of_nonneg_left (by positivity))
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hh)
  refine h.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hr.budget S V) (by norm_num : (0:ℝ) ≤ 128))).trans ?_)
  rw [energyPrice]
  nlinarith only [he,hn,le_mul_of_one_le_left (add_nonneg he hn) hh]

/-- A history in the successive cell trees. The first field is the
input, the second is the repeated copy of the last retained field.
The mask tracks precisely the locations where no terminal face is
copied. The two real arguments accumulate noise and squared error. -/
inductive Bundle (k : ℕ) : ℕ → ∀ {n : Axis → ℕ}, Field (Box n) SU2 →
    Field (Box n) SU2 → Mask n → ℝ → ℝ → Prop where
  | stop {n : Axis → ℕ} (V : Field (Box n) SU2) :
      Bundle k 0 V V (fun _ _ _ => False) 0 0
  | step {n : Axis → ℕ} [∀ i, NeZero (n i)] {m : ℕ}
      {U : Field (Box (dilate k n)) SU2} {V R : Field (Box n) SU2}
      {S : Mask n} {N D : ℝ} {r : Box n → Rank}
      (hr : Rooted k r U) (h : Bundle k m V R S N D) :
      Bundle k (m+1) U (copy k R) (liftMask k S)
        (linkNoise U V univ + N) (mass U (copy k R) + D)

variable {m : ℕ} {V R : Field (Box n) SU2} {S : Mask n} {N D : ℝ}

omit [∀ i, NeZero (n i)] in
theorem Bundle.zero (h : Bundle k m V R S N D) :
    ∀ x i j, S x i j → front R x i j = 0 := by
  induction h with
  | stop => simp
  | @step n hn m U V R S N D r hr h ih =>
    intro y i j hy
    obtain ⟨⟨x,⟨z,hz⟩⟩,rfl⟩ := point_bij (n := n) k |>.surjective y
    rw [copy_front R x hz]
    split
    · exact ih x i j ((lift_point S x hz i j).mp hy ‹_›)
    · rfl

omit [∀ i, NeZero (n i)] in
theorem Bundle.nonneg (h : Bundle k m V R S N D) : 0 ≤ N ∧ 0 ≤ D := by
  induction h with
  | stop => exact ⟨le_rfl, le_rfl⟩
  | step hr h ih =>
    exact ⟨add_nonneg (linkNoise_nn _ _ _) ih.1, add_nonneg (mass_nn _ _) ih.2⟩

theorem Bundle.first (h : Bundle k m V R S N D) : mass V R ≤ D := by
  cases h with
  | stop => simp [mass,gap]
  | step _ h => exact le_add_of_nonneg_right h.nonneg.2

private theorem combine {x y e f w c p g u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : 0 ≤ w) (hc : 1 ≤ c) (hp : 0 ≤ p) (hg : 1 ≤ g)
    (hf : e ≤ g*x) (ht : u ≤ c * (e+y)) (h : f ≤ w*p*x + (1+w)*u) :
    f ≤ (w*p + (1+w)*g) * c * (x+y) := by
  have hc' : 0 ≤ c := le_trans zero_le_one hc
  have h₁ : x ≤ c * (x+y) :=
    (le_add_of_nonneg_right hy).trans (le_mul_of_one_le_left (add_nonneg hx hy) hc)
  have h₂ : e + y ≤ g * (x+y) := by
    rw [mul_add]
    exact add_le_add hf (le_mul_of_one_le_left hy hg)
  have h₃ := ht.trans (mul_le_mul_of_nonneg_left h₂ hc')
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hw hp))
    (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 1+w))).trans_eq ?_)
  ring

/-- Volume-independent nonlinear coercivity in cell gauge, with
cost exponential in the number of elementary integrations in a group.
No restriction is placed on the retained field or on the path means. -/
theorem Bundle.coercive (h : Bundle k m V R S N D) :
    D ≤ groupPrice k ^ m * (energy S V + N) := by
  rename_i hsize
  revert hsize
  induction h with
  | stop => intro; simp [energy,charge]
  | @step n hn m U V R S N D r hr h ih =>
    intro hsize
    rw [pow_succ',← add_assoc]
    have hn' := linkNoise_nn univ V U
    have hu := energy_nn (liftMask k S) U
    apply combine (add_nonneg hu hn') h.nonneg.1
      (by positivity : 0 ≤ 2*(2*(k:ℝ)+1)^3) (one_le_pow₀ (groupPrice_one k))
      (localPrice_nn k) (energyPrice_one k) (hr.energy_step S V) (@ih hn)
    have hm := mass_triangle U (copy k V) (copy k R)
    rw [scale_mass] at hm
    nlinarith only [hm,hr.budget S V,
      mul_le_mul_of_nonneg_left h.first (by positivity : 0 ≤ (2*(k:ℝ)+1)^3)]

/-- Explicit price per ternary integration in this bound. -/
theorem ternary_price : groupPrice 1 = 9121462874 := by
  norm_num [groupPrice,energyPrice,localPrice,cellPrice,linkPrice]

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge
