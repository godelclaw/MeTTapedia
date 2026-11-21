import Mathlib

/-!
# Boundary variation of finite hexagonal cell chains

A nonzero finite integer sequence has total variation at least two.
Applying this along three lattice directions bounds the boundary of a
cell chain that retains the central seven-cell patch. Multiplicities are
allowed; no injective drawing is assumed. The interpretation of such a
chain by an actual spherical reduction is a separate geometric obligation.
-/
namespace FourColor.HexCellVariation

noncomputable section
open scoped BigOperators

variable {α : Type*}

def mass (f : α →₀ ℤ) : ℤ := f.sum fun _ n => n

def variation (f : α →₀ ℤ) : ℤ := f.sum fun _ n => |n|

theorem variation_nonnegative (f : α →₀ ℤ) : 0 ≤ variation f := by
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem variation_zero : variation (0 : α →₀ ℤ) = 0 := by
  simp [variation]

theorem abs_mass_le (f : α →₀ ℤ) : |mass f| ≤ variation f :=
  Finset.abs_sum_le_sum_abs _ _

theorem variation_add (f g : α →₀ ℤ) :
    variation (f + g) ≤ variation f + variation g := by
  classical
  unfold variation
  rw [Finsupp.sum_of_support_subset (f + g) Finsupp.support_add _ (by simp),
    Finsupp.sum_of_support_subset f Finset.subset_union_left _ (by simp),
    Finsupp.sum_of_support_subset g Finset.subset_union_right _ (by simp),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le (f i) (g i)

theorem variation_sum {ι : Type*} (s : Finset ι) (f : ι → α →₀ ℤ) :
    variation (∑ i ∈ s, f i) ≤ ∑ i ∈ s, variation (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [variation]
  | @insert i s outside ih =>
    simp only [Finset.sum_insert outside]
    exact (variation_add _ _).trans (add_le_add (le_refl _) ih)

/-- Repeated edge labels and opposite signs may cancel. Counting actual
    signed occurrences still bounds the norm of the resulting chain. -/
theorem signed_occurrences {ι : Type*} [Fintype ι] (edge : ι → α) (sign : ι → ℤ)
    (unit : ∀ i, |sign i| ≤ 1) :
    variation (∑ i, Finsupp.single (edge i) (sign i)) ≤ Fintype.card ι := by
  have bound := variation_sum Finset.univ (fun i => Finsupp.single (edge i) (sign i))
  have single : ∀ i, variation (Finsupp.single (edge i) (sign i)) = |sign i| := by
    intro i
    simp [variation]
  simp_rw [single] at bound
  calc
    _ ≤ ∑ i : ι, |sign i| := bound
    _ ≤ ∑ _i : ι, (1 : ℤ) := Finset.sum_le_sum (fun i _ => unit i)
    _ = _ := by simp

theorem zero_mass_nonzero (f : α →₀ ℤ) (zero : mass f = 0) (nonzero : f ≠ 0) :
    2 ≤ variation f := by
  classical
  obtain ⟨i, different⟩ := Finsupp.ne_iff.mp nonzero
  have hmass := Finsupp.add_sum_erase' f i (fun _ n => n) (fun _ => rfl)
  have hvar := Finsupp.add_sum_erase' f i (fun _ n => |n|) (fun _ => abs_zero)
  change f i + mass (f.erase i) = mass f at hmass
  change |f i| + variation (f.erase i) = variation f at hvar
  have rest := abs_mass_le (f.erase i)
  have restValue : mass (f.erase i) = -f i := by omega
  rw [restValue, abs_neg] at rest
  have magnitude : 1 ≤ |f i| := by
    change f i ≠ 0 at different
    have := abs_nonneg (f i)
    have : |f i| ≠ 0 := abs_ne_zero.mpr different
    omega
  omega

def shift (f : ℤ →₀ ℤ) : ℤ →₀ ℤ :=
  Finsupp.equivMapDomain (Equiv.addRight (-1)) f

@[simp] theorem shift_apply (f : ℤ →₀ ℤ) (i : ℤ) : shift f i = f (i + 1) := by
  simp [shift]

def difference (f : ℤ →₀ ℤ) : ℤ →₀ ℤ := f - shift f

@[simp] theorem difference_zero : difference 0 = 0 := by
  simp [difference, shift]

@[simp] theorem difference_apply (f : ℤ →₀ ℤ) (i : ℤ) :
    difference f i = f i - f (i + 1) := by
  simp [difference]

theorem difference_mass (f : ℤ →₀ ℤ) : mass (difference f) = 0 := by
  unfold mass difference
  rw [Finsupp.sum_sub_index (fun _ _ _ => rfl)]
  simp [shift]

theorem difference_nonzero (f : ℤ →₀ ℤ) (nonzero : f ≠ 0) : difference f ≠ 0 := by
  classical
  have occupied := Finsupp.support_nonempty_iff.mpr nonzero
  let m := f.support.max' occupied
  have at_m : f m ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)
  have after_m : f (m + 1) = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro inside
    have : m + 1 ≤ m := Finset.le_max' _ _ inside
    omega
  intro vanishes
  have value := DFunLike.congr_fun vanishes m
  simp only [difference_apply, after_m, sub_zero, Finsupp.coe_zero,
    Pi.zero_apply] at value
  exact at_m value

def lineVariation (f : ℤ →₀ ℤ) : ℤ := variation (difference f)

theorem line_nonnegative (f : ℤ →₀ ℤ) : 0 ≤ lineVariation f :=
  variation_nonnegative _

@[simp] theorem line_zero : lineVariation 0 = 0 := by
  simp [lineVariation, difference, shift, variation]

theorem line_nonzero (f : ℤ →₀ ℤ) (nonzero : f ≠ 0) : 2 ≤ lineVariation f :=
  zero_mass_nonzero _ (difference_mass f) (difference_nonzero f nonzero)

/-- Coordinates are `(row, position along the row)`. The last direction
    follows `(1,-1)`; the other two follow the coordinate axes. -/
def chart (d : Fin 3) : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
  if d = 0 then Equiv.prodComm ℤ ℤ
  else if d = 1 then Equiv.refl _
  else
    { toFun := fun p => (p.1 + p.2, p.1)
      invFun := fun p => (p.2, p.1 - p.2)
      left_inv := by intro p; ext <;> simp
      right_inv := by intro p; ext <;> simp }

def rows (w : (ℤ × ℤ) →₀ ℤ) (d : Fin 3) : ℤ →₀ ℤ →₀ ℤ :=
  (Finsupp.equivMapDomain (chart d) w).curry

@[simp] theorem row_apply (w : (ℤ × ℤ) →₀ ℤ) (d : Fin 3) (r i : ℤ) :
    rows w d r i = w ((chart d).symm (r,i)) := by
  simp [rows]

def rowVariation (f : ℤ →₀ ℤ →₀ ℤ) : ℤ :=
  f.sum fun _ line => lineVariation line

theorem three_rows (f : ℤ →₀ ℤ →₀ ℤ)
    (negative : f (-1) ≠ 0) (middle : f 0 ≠ 0) (positive : f 1 ≠ 0) :
    6 ≤ rowVariation f := by
  classical
  have subset : ({-1,0,1} : Finset ℤ) ⊆ f.support := by
    intro r inside
    simp only [Finset.mem_insert, Finset.mem_singleton] at inside
    rcases inside with rfl | rfl | rfl
    · exact Finsupp.mem_support_iff.mpr negative
    · exact Finsupp.mem_support_iff.mpr middle
    · exact Finsupp.mem_support_iff.mpr positive
  have upper := Finset.sum_le_sum_of_subset_of_nonneg subset
    (fun r _ _ => line_nonnegative (f r))
  have exact_three : (∑ r ∈ ({-1,0,1} : Finset ℤ), lineVariation (f r)) =
      lineVariation (f (-1)) + lineVariation (f 0) + lineVariation (f 1) := by
    simp
    ring
  rw [exact_three] at upper
  have first := line_nonzero _ negative
  have second := line_nonzero _ middle
  have third := line_nonzero _ positive
  change _ ≤ rowVariation f at upper
  omega

def boundary (w : (ℤ × ℤ) →₀ ℤ) : ℤ :=
  ∑ d : Fin 3, rowVariation (rows w d)

def rowEdges (f : ℤ →₀ ℤ →₀ ℤ) : (ℤ × ℤ) →₀ ℤ :=
  (f.mapRange difference difference_zero).uncurry

theorem rowEdges_variation (f : ℤ →₀ ℤ →₀ ℤ) :
    variation (rowEdges f) = rowVariation f := by
  unfold variation rowEdges
  rw [Finsupp.sum_uncurry_index]
  rw [Finsupp.sum_mapRange_index (by simp)]
  rfl

def edges (w : (ℤ × ℤ) →₀ ℤ) : (Fin 3 × (ℤ × ℤ)) →₀ ℤ :=
  (Finsupp.equivFunOnFinite.symm (fun d => rowEdges (rows w d))).uncurry

theorem edges_variation (w : (ℤ × ℤ) →₀ ℤ) : variation (edges w) = boundary w := by
  unfold variation edges
  rw [Finsupp.sum_uncurry_index]
  rw [Finsupp.sum_fintype _ _ (by simp)]
  change (∑ d : Fin 3, variation (rowEdges (rows w d))) = boundary w
  simp_rw [rowEdges_variation]
  rfl

theorem boundary_le_occurrences (w : (ℤ × ℤ) →₀ ℤ)
    {ι : Type*} [Fintype ι] (edge : ι → Fin 3 × (ℤ × ℤ)) (sign : ι → ℤ)
    (unit : ∀ i, |sign i| ≤ 1)
    (identity : edges w = ∑ i, Finsupp.single (edge i) (sign i)) :
    boundary w ≤ Fintype.card ι := by
  rw [← edges_variation, identity]
  exact signed_occurrences edge sign unit

/-- Five of the seven central cells already meet three parallel rows in
    each direction. Nonnegative growth of a seven-cell seed preserves
    these hypotheses even if developed cells overlap. -/
theorem seed_boundary (w : (ℤ × ℤ) →₀ ℤ)
    (center : w (0, 0) ≠ 0) (east : w (1, 0) ≠ 0) (west : w (-1, 0) ≠ 0)
    (north : w (0, 1) ≠ 0) (south : w (0, -1) ≠ 0) : 18 ≤ boundary w := by
  have at_point (d : Fin 3) (r i : ℤ) (present : w ((chart d).symm (r, i)) ≠ 0) :
      rows w d r ≠ 0 := by
    intro zero
    apply present
    simpa only [row_apply, Finsupp.coe_zero, Pi.zero_apply] using DFunLike.congr_fun zero i
  have occupied : ∀ d : Fin 3, rows w d (-1) ≠ 0 ∧
      rows w d 0 ≠ 0 ∧ rows w d 1 ≠ 0 := by
    intro d
    fin_cases d
    · refine ⟨?_, ?_, ?_⟩
      · exact at_point 0 (-1) 0 (by simpa [chart] using south)
      · exact at_point 0 0 0 (by simpa [chart] using center)
      · exact at_point 0 1 0 (by simpa [chart] using north)
    · refine ⟨?_, ?_, ?_⟩
      · exact at_point 1 (-1) 0 (by simpa [chart] using west)
      · exact at_point 1 0 0 (by simpa [chart] using center)
      · exact at_point 1 1 0 (by simpa [chart] using east)
    · refine ⟨?_, ?_, ?_⟩
      · exact at_point 2 (-1) 0 (by simpa [chart] using south)
      · exact at_point 2 0 0 (by simpa [chart] using center)
      · exact at_point 2 1 0 (by simpa [chart] using north)
  have bounds : ∀ d : Fin 3, 6 ≤ rowVariation (rows w d) := fun d =>
    three_rows _ (occupied d).1 (occupied d).2.1 (occupied d).2.2
  have first := bounds 0
  have second := bounds 1
  have third := bounds 2
  simp only [boundary, Fin.sum_univ_three]
  omega

end
end FourColor.HexCellVariation
