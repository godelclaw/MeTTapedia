import Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge.Cell
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Nonlinear control of the scale-two Wilson fiber

The coordinate-path gauge fixes every even anchor and preserves the actual
ordered coarse links. On the identity fiber, the remaining fine links are
controlled by local plaquette holonomies. Two rooted configurations with the
same arbitrary coarse field are controlled by their holonomy differences,
yielding a uniform tangent coercivity estimate. All constants are independent
of volume; action-Hessian curvature remainders are a separate issue.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical BigOperators Matrix.Norms.Frobenius

namespace Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot WilsonMaxwellBlock

variable {n : ℕ} {E : Type*} [Group E]

def pathFactor (U : Link 4 (doubleIndex n) → E) (x : Site 4 (doubleIndex n)) (μ : Fin 4) : E :=
  if parity x μ = 1 then U (pathSite x μ, μ) else 1

/-- Ordered parallel transport from each even anchor to its parity corner. -/
def coordinateGauge (U : Link 4 (doubleIndex n) → E) (x : Site 4 (doubleIndex n)) : E :=
  pathFactor U x 0 * pathFactor U x 1 * pathFactor U x 2 * pathFactor U x 3

def gaugeFix (U : Link 4 (doubleIndex n) → E) : Link 4 (doubleIndex n) → E :=
  WilsonDyadicGeometry.gaugeAct (coordinateGauge U) U

def cellField (U : Link 4 (doubleIndex n) → E) (y : Site 4 n) : Cell.Field E :=
  fun v μ => U (embed y v, μ)

theorem coordinateGauge_embed (U : Link 4 (doubleIndex n) → E)
    (y : Site 4 n) (v : BlockVertex) :
    coordinateGauge U (embed y v) = Cell.transport (cellField U y) v := by
  simp only [coordinateGauge, pathFactor, parity_embed_eq_one, pathSite_embed,
    Cell.transport, cellField]

@[simp] theorem coordinateGauge_doubleSite (U : Link 4 (doubleIndex n) → E) (y : Site 4 n) :
    coordinateGauge U (doubleSite y) = 1 := by
  have he : embed y WilsonMaxwellBlock.Cell.zero = doubleSite y := by
    ext i; fin_cases i <;> simp [embed, WilsonMaxwellBlock.Cell.zero, doubleSite]
  rw [← he, coordinateGauge_embed]
  simp [Cell.transport, WilsonMaxwellBlock.Cell.zero]

/-- The nonlinear gauge fixes the coarse configuration exactly. -/
@[simp] theorem block_gaugeFix (U : Link 4 (doubleIndex n) → E) :
    blockField (gaugeFix U) = blockField U := by
  rw [gaugeFix, blockField_gaugeAct]
  funext l
  simp only [coordinateGauge_doubleSite, WilsonDyadicGeometry.gaugeAct, one_mul,
    inv_one, mul_one]

theorem cellField_face (U : Link 4 (doubleIndex n) → E) (y : Site 4 n)
    (v : BlockVertex) (μ ν : Fin 4) (hμ : (v μ).val < 2) (hν : (v ν).val < 2) :
    Cell.face (cellField U y) v μ ν =
      U (embed y v, μ) * U (embed y v + step μ, ν) *
        (U (embed y v + step ν, μ))⁻¹ * (U (embed y v, ν))⁻¹ := by
  simp only [Cell.face, cellField, embed_next y v μ hμ, embed_next y v ν hν]

theorem cellField_block (U : Link 4 (doubleIndex n) → E) (y : Site 4 n) (μ : Fin 4) :
    Cell.block (cellField U y) μ = blockField U (y, μ) := by
  have he : embed y WilsonMaxwellBlock.Cell.zero = doubleSite y := by
    ext i; fin_cases i <;> simp [embed, WilsonMaxwellBlock.Cell.zero, doubleSite]
  have hz : (WilsonMaxwellBlock.Cell.zero μ).val < 2 := by
    fin_cases μ <;> decide
  simp only [Cell.block, cellField, embed_next y WilsonMaxwellBlock.Cell.zero μ hz,
    he, blockField, blockEdge_zero, blockEdge_one]

theorem gaugeFix_cell (U : Link 4 (doubleIndex n) → E) (y : Site 4 n)
    (b : WilsonMaxwellBlock.Cell.Corner) (μ : Fin 4) :
    gaugeFix U (embed y (WilsonMaxwellBlock.Cell.corner b), μ) =
      Cell.transport (cellField U y) (WilsonMaxwellBlock.Cell.corner b) *
        cellField U y (WilsonMaxwellBlock.Cell.corner b) μ *
        (Cell.transport (cellField U y)
          (WilsonMaxwellBlock.Cell.next (WilsonMaxwellBlock.Cell.corner b) μ))⁻¹ := by
  have hlt : (WilsonMaxwellBlock.Cell.corner b μ).val < 2 := by
    rw [WilsonMaxwellBlock.Cell.corner_apply]; exact (b μ).isLt
  simp only [gaugeFix, WilsonDyadicGeometry.gaugeAct, ← embed_next y _ μ hlt,
    coordinateGauge_embed, cellField]

/-- Local nonlinear estimate with the same eight face slots as the linear gauge. -/
theorem gaugeFix_length_le (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Link 4 (doubleIndex n) → E)
    (hB : blockField U = 1) (y : Site 4 n) (b : WilsonMaxwellBlock.Cell.Corner) (μ : Fin 4) :
    δ (gaugeFix U (embed y (WilsonMaxwellBlock.Cell.corner b), μ)) ≤
      ∑ ν : Fin 4, ∑ j : Fin 2, δ (Cell.faceTerm (cellField U y) b μ ν j) := by
  rw [gaugeFix_cell]
  exact Cell.transport_length_le δ hc (cellField U y)
    (fun ν => (cellField_block U y ν).trans (congrFun hB (y, ν))) b μ

def curvatureEnergy (δ : GroupSeminorm E) (U : Link 4 (doubleIndex n) → E) : ℝ :=
  ∑ p : Plaquette 4 (doubleIndex n), δ (holonomy (fun i => U (linkAt p i))) ^ 2

theorem curvatureEnergy_nonneg (δ : GroupSeminorm E) (U : Link 4 (doubleIndex n) → E) :
    0 ≤ curvatureEnergy δ U := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem seminorm_holonomy_sq_le (δ : GroupSeminorm E) (v : Fin 4 → E) :
    δ (holonomy v)^2 ≤ 4*∑i : Fin 4,δ (v i)^2 := by
  have h0 := map_mul_le_add δ (v 0) (v 1)
  have h1 := map_mul_le_add δ (v 0*v 1) ((v 2)⁻¹)
  have h2 := map_mul_le_add δ (v 0*v 1*(v 2)⁻¹) ((v 3)⁻¹)
  simp only [map_inv_eq_map] at h1 h2
  have h : δ (holonomy v) ≤ ∑i : Fin 4,δ (v i) := by
    change δ (v 0*v 1*(v 2)⁻¹*(v 3)⁻¹) ≤ _
    simp only [Fin.sum_univ_four]
    linarith
  have hs := (sq_le_sq₀ (apply_nonneg δ _) (Finset.sum_nonneg (fun i _ => apply_nonneg δ _))).mpr h
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin 4 => δ (v i))
  norm_num only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] at hcs
  exact hs.trans hcs

theorem curvatureEnergy_le_linkEnergy (δ : GroupSeminorm E) (U : Link 4 (doubleIndex n) → E) :
    curvatureEnergy δ U ≤ 256*∑l : Link 4 (doubleIndex n),δ (U l)^2 := by
  unfold curvatureEnergy
  calc
    _ ≤ ∑p : Plaquette 4 (doubleIndex n),4*∑i : Fin 4,δ (U (linkAt p i))^2 :=
      Finset.sum_le_sum (fun p _ => seminorm_holonomy_sq_le δ _)
    _ = 4*∑i : Fin 4,∑p : Plaquette 4 (doubleIndex n),δ (U (linkAt p i))^2 := by
      rw [←Finset.mul_sum,Finset.sum_comm]
    _ ≤ 4*∑_i : Fin 4,16*∑l : Link 4 (doubleIndex n),δ (U l)^2 := by
      gcongr with i _
      convert! sum_linkAt_weight_le (fun l => δ (U l)^2) (fun l => sq_nonneg _) i using 1 <;> norm_num
    _ = _ := by simp;ring

theorem pair_curvatureEnergy_le_linkEnergy (δ : GroupSeminorm E)
    (hc : ∀g U,δ (g*U*g⁻¹)=δ U) (U V : Link 4 (doubleIndex n) → E) :
    (∑p : Plaquette 4 (doubleIndex n),
      δ (holonomy (fun i => U (linkAt p i))*(holonomy (fun i => V (linkAt p i)))⁻¹)^2) ≤
      256*∑l : Link 4 (doubleIndex n),δ (U l*(V l)⁻¹)^2 :=
  curvatureEnergy_le_linkEnergy (pairDifference δ hc) (fun l => (U l,V l))

theorem potential_mul_le (U V : SU2) :
    SU2WilsonBlockIntegration.potential (U * V) ≤
      2 * (SU2WilsonBlockIntegration.potential U + SU2WilsonBlockIntegration.potential V) := by
  have h := map_mul_le_add length U V
  have hs := (sq_le_sq₀ (apply_nonneg length _) (add_nonneg (apply_nonneg length _) (apply_nonneg length _))).mpr h
  have hsum : (length U+length V)^2≤2*(length U^2+length V^2) := by nlinarith [sq_nonneg (length U-length V)]
  have hh := hs.trans hsum
  simp only [length_sq_potential] at hh
  nlinarith

theorem sum_cellFace_sq_le (δ : GroupSeminorm E) (U : Link 4 (doubleIndex n) → E)
    (v : BlockVertex) (μ ν : Fin 4) (hμν : μ < ν)
    (hμ : (v μ).val < 2) (hν : (v ν).val < 2) :
    (∑ y : Site 4 n, δ (Cell.face (cellField U y) v μ ν)^2) ≤ curvatureEnergy δ U := by
  simp_rw [cellField_face U _ v μ ν hμ hν]
  let e : Site 4 n → Plaquette 4 (doubleIndex n) := fun y => (embed y v, ⟨(μ, ν), hμν⟩)
  apply Finset.sum_le_sum_of_injOn e
  · intro x _ y _ h
    exact embed_injective v (congrArg Prod.fst h)
  · exact Finset.subset_univ _
  · intro y _
    exact le_rfl
  · intro p _ _
    exact sq_nonneg _

theorem sum_faceTerm_sq_le (δ : GroupSeminorm E) (U : Link 4 (doubleIndex n) → E)
    (b : WilsonMaxwellBlock.Cell.Corner) (μ ν : Fin 4) (j : Fin 2) :
    (∑ y : Site 4 n, δ (Cell.faceTerm (cellField U y) b μ ν j)^2) ≤ curvatureEnergy δ U := by
  unfold Cell.faceTerm
  split_ifs with hb hμν hj hνμ
  · simpa using curvatureEnergy_nonneg δ U
  · exact sum_cellFace_sq_le δ U _ μ ν hμν
      (pathPrefix_lt_two b ν μ) (pathPrefix_lt_two b ν ν)
  · simpa using curvatureEnergy_nonneg δ U
  · exact sum_cellFace_sq_le δ U _ ν μ hνμ.1
      (shiftedPrefix_lt_two b ν μ ν j) (shiftedPrefix_lt_two b ν μ μ j)
  · simpa using curvatureEnergy_nonneg δ U

theorem gaugeFix_sq_le (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Link 4 (doubleIndex n) → E)
    (hB : blockField U = 1) (y : Site 4 n) (b : WilsonMaxwellBlock.Cell.Corner) (μ : Fin 4) :
    δ (gaugeFix U (embed y (WilsonMaxwellBlock.Cell.corner b), μ))^2 ≤
      8 * ∑ ν : Fin 4, ∑ j : Fin 2, (δ (Cell.faceTerm (cellField U y) b μ ν j))^2 := by
  have h := gaugeFix_length_le δ hc U hB y b μ
  have hs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun p : Fin 4 × Fin 2 => δ (Cell.faceTerm (cellField U y) b μ p.1 p.2))
  simp only [Fintype.sum_prod_type, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, show (4:ℝ)*2=8 by norm_num] at hs
  have hnonneg := apply_nonneg δ (gaugeFix U (embed y (WilsonMaxwellBlock.Cell.corner b), μ))
  exact ((sq_le_sq₀ hnonneg (hnonneg.trans h)).mpr h).trans hs

theorem sum_gaugeFix_cell_sq_le (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Link 4 (doubleIndex n) → E)
    (hB : blockField U = 1) (b : WilsonMaxwellBlock.Cell.Corner) (μ : Fin 4) :
    (∑ y : Site 4 n, δ (gaugeFix U (embed y (WilsonMaxwellBlock.Cell.corner b), μ))^2) ≤
      64 * curvatureEnergy δ U := by
  calc
    _ ≤ ∑ y : Site 4 n, 8 * ∑ ν : Fin 4, ∑ j : Fin 2,
        (δ (Cell.faceTerm (cellField U y) b μ ν j))^2 :=
      Finset.sum_le_sum fun y _ => gaugeFix_sq_le δ hc U hB y b μ
    _ = 8 * ∑ ν : Fin 4, ∑ j : Fin 2, ∑ y : Site 4 n,
        (δ (Cell.faceTerm (cellField U y) b μ ν j))^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro ν _
      rw [Finset.sum_comm]
    _ ≤ 8 * ∑ _ν : Fin 4, ∑ _j : Fin 2, curvatureEnergy δ U := by
      gcongr with ν _ j _
      exact sum_faceTerm_sq_le δ U b μ ν j
    _ = 64 * curvatureEnergy δ U := by simp; ring

/-- An actual group-valued coercive estimate, uniform over the fine torus.
No small-field or coupling hypothesis is used. -/
theorem gaugeFix_energy_le (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Link 4 (doubleIndex n) → E)
    (hB : blockField U = 1) :
    (∑ l : Link 4 (doubleIndex n), δ (gaugeFix U l)^2) ≤ 4096 * curvatureEnergy δ U := by
  rw [Fintype.sum_prod_type]
  rw [← Equiv.sum_comp (siteEquiv n)]
  simp only [Fintype.sum_prod_type, siteEquiv, Equiv.coe_fn_mk]
  rw [Finset.sum_comm]
  calc
    _ = ∑ b : WilsonMaxwellBlock.Cell.Corner, ∑ μ : Fin 4, ∑ y : Site 4 n,
        δ (gaugeFix U (embed y (WilsonMaxwellBlock.Cell.corner b), μ))^2 := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
    _ ≤ ∑ _b : WilsonMaxwellBlock.Cell.Corner, ∑ _μ : Fin 4, 64 * curvatureEnergy δ U := by
      gcongr with b _ μ _
      exact sum_gaugeFix_cell_sq_le δ hc U hB b μ
    _ = 4096 * curvatureEnergy δ U := by norm_num [Fintype.card_fun]; ring

/-- Frobenius control for SU(2), with the same constant as the linear estimate. -/
theorem su2_gaugeFix_energy_le (U : Link 4 (doubleIndex n) → SU2) (hB : blockField U = 1) :
    (∑ l, ‖(gaugeFix U l).val - 1‖^2) ≤
      4096 * ∑ p : Plaquette 4 (doubleIndex n), ‖(holonomy (fun i => U (linkAt p i))).val - 1‖^2 :=
  gaugeFix_energy_le length length_conjugate U hB

/-- The actual positive plaquette in a path-exchange slot. -/
def faceSlot (y : Site 4 n) (b : WilsonMaxwellBlock.Cell.Corner)
    (μ ν : Fin 4) (j : Fin 2) : Option (Plaquette 4 (doubleIndex n)) :=
  if b ν = 0 then none else
  if hμν : μ < ν then
    if j = 0 then some (embed y (WilsonMaxwellBlock.Cell.pathPrefix b ν), ⟨(μ,ν), hμν⟩)
    else none else
  if hνμ : ν < μ ∧ b μ = 1 then
    some (embed y (WilsonMaxwellBlock.Cell.shiftedPrefix b ν μ j), ⟨(ν,μ), hνμ.1⟩)
  else none

def neighborhood (y : Site 4 n) (b : WilsonMaxwellBlock.Cell.Corner) (μ : Fin 4) :
    Finset (Plaquette 4 (doubleIndex n)) :=
  Finset.univ.biUnion (fun i : Fin 4 × Fin 2 => (faceSlot y b μ i.1 i.2).toFinset)

theorem card_neighborhood_le (y : Site 4 n) (b : WilsonMaxwellBlock.Cell.Corner) (μ : Fin 4) :
    (neighborhood y b μ).card ≤ 8 := by
  apply (Finset.card_biUnion_le_card_mul _ _ 1 (fun i _ => ?_)).trans (by norm_num)
  cases faceSlot y b μ i.1 i.2 <;> simp

theorem faceTerm_eq_slot (U : Link 4 (doubleIndex n) → E) (y : Site 4 n)
    (b : WilsonMaxwellBlock.Cell.Corner) (μ ν : Fin 4) (j : Fin 2) :
    Cell.faceTerm (cellField U y) b μ ν j =
      (faceSlot y b μ ν j).elim 1 (fun p => holonomy (fun i => U (linkAt p i))) := by
  simp only [faceSlot, Cell.faceTerm]
  split_ifs with hb hμν hj hνμ
  · rfl
  · rw [cellField_face U y _ μ ν (pathPrefix_lt_two b ν μ) (pathPrefix_lt_two b ν ν)]
    rfl
  · rfl
  · rw [cellField_face U y _ ν μ (shiftedPrefix_lt_two b ν μ ν j)
      (shiftedPrefix_lt_two b ν μ μ j)]
    rfl
  · rfl

theorem faceTerm_sq_le_neighborhood (δ : GroupSeminorm E) (U : Link 4 (doubleIndex n) → E)
    (y : Site 4 n) (b : WilsonMaxwellBlock.Cell.Corner) (μ ν : Fin 4) (j : Fin 2) :
    δ (Cell.faceTerm (cellField U y) b μ ν j)^2 ≤
      ∑ p ∈ neighborhood y b μ, δ (holonomy (fun i => U (linkAt p i)))^2 := by
  rw [faceTerm_eq_slot]
  cases hs : faceSlot y b μ ν j with
  | none => simp only [Option.elim_none, map_one_eq_zero, zero_pow (by decide : 2 ≠ 0)]
            exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  | some p =>
    simp only [Option.elim_some]
    apply Finset.single_le_sum (s := neighborhood y b μ)
      (f := fun q => δ (holonomy (fun i => U (linkAt q i)))^2)
      (fun q _ => sq_nonneg _) ?_
    apply Finset.mem_biUnion.mpr
    exact ⟨(ν,j), Finset.mem_univ _, by simp [hs]⟩

/-- A set-based local estimate: at most eight plaquettes, independently of
the period. The sharper slot estimate is `gaugeFix_sq_le`. -/
theorem gaugeFix_local_le (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Link 4 (doubleIndex n) → E)
    (hB : blockField U = 1) (y : Site 4 n) (b : WilsonMaxwellBlock.Cell.Corner) (μ : Fin 4) :
    δ (gaugeFix U (embed y (WilsonMaxwellBlock.Cell.corner b), μ))^2 ≤
      64 * ∑ p ∈ neighborhood y b μ, δ (holonomy (fun i => U (linkAt p i)))^2 := by
  apply (gaugeFix_sq_le δ hc U hB y b μ).trans
  calc
    _ ≤ 8 * ∑ _ν : Fin 4, ∑ _j : Fin 2,
        ∑ p ∈ neighborhood y b μ, δ (holonomy (fun i => U (linkAt p i)))^2 := by
      gcongr with ν _ j _
      exact faceTerm_sq_le_neighborhood δ U y b μ ν j
    _ = _ := by simp; ring

theorem dist_embed_le_two (y : Site 4 n) (v w : BlockVertex) (μ ν : Fin 4) :
    dist (embed y v, μ) (embed y w, ν) ≤ 2 := by
  rw [dist_link_eq]
  apply (dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 2)).mpr
  intro i
  change dist (coordinateCircle (doubleIndex n) (embed y v i))
    (coordinateCircle (doubleIndex n) (embed y w i)) ≤ 2
  simp only [embed, map_add, dist_add_left]
  have hcast (j : Fin 3) : coordinateCircle (doubleIndex n) (j.val : ZMod (doubleIndex n + 3)) =
      ((j.val : ℝ) : AddCircle (doubleIndex n + 3 : ℝ)) := by
    simpa using coordinateCircle_intCast (doubleIndex n) (j.val : ℤ)
  rw [hcast, hcast, dist_eq_norm, ← AddCircle.coe_sub]
  apply (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (doubleIndex n + 3 : ℝ))
    (m := (v i).val - (w i).val)).trans
  rw [Real.norm_eq_abs, abs_le]
  have hv : ((v i).val : ℝ) ≤ 2 := by exact_mod_cast (show (v i).val ≤ 2 by omega)
  have hw : ((w i).val : ℝ) ≤ 2 := by exact_mod_cast (show (w i).val ≤ 2 by omega)
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (v i).val, Nat.cast_nonneg (α := ℝ) (w i).val]

/-- Every source plaquette is within two fine-lattice units of the controlled
link, including when its cell crosses the periodic seam. -/
theorem neighborhood_radius (y : Site 4 n) (b : WilsonMaxwellBlock.Cell.Corner) (μ : Fin 4)
    (p : Plaquette 4 (doubleIndex n)) (hp : p ∈ neighborhood y b μ) :
    dist (embed y (WilsonMaxwellBlock.Cell.corner b), μ) (linkAt p 0) ≤ 2 := by
  obtain ⟨⟨ν,j⟩, _, h⟩ := Finset.mem_biUnion.mp hp
  have hs : faceSlot y b μ ν j = some p := by simpa using h
  unfold faceSlot at hs
  split_ifs at hs <;> cases hs <;> exact dist_embed_le_two _ _ _ _ _

def linkNeighborhood (l : Link 4 (doubleIndex n)) : Finset (Plaquette 4 (doubleIndex n)) :=
  neighborhood (lowerSite l.1) (parity l.1) l.2

theorem card_linkNeighborhood_le (l : Link 4 (doubleIndex n)) : (linkNeighborhood l).card ≤ 8 :=
  card_neighborhood_le _ _ _

theorem linkNeighborhood_radius (l : Link 4 (doubleIndex n)) (p : Plaquette 4 (doubleIndex n))
    (hp : p ∈ linkNeighborhood l) : dist l (linkAt p 0) ≤ 2 := by
  simpa only [embed_lowerSite_parity] using neighborhood_radius (lowerSite l.1) (parity l.1) l.2 p hp

theorem su2_gaugeFix_local_le (U : Link 4 (doubleIndex n) → SU2) (hB : blockField U = 1)
    (l : Link 4 (doubleIndex n)) :
    ‖(gaugeFix U l).val - 1‖^2 ≤
      64 * ∑ p ∈ linkNeighborhood l, ‖(holonomy (fun i => U (linkAt p i))).val - 1‖^2 := by
  change length (gaugeFix U l)^2 ≤
    64 * ∑ p ∈ linkNeighborhood l, length (holonomy (fun i => U (linkAt p i)))^2
  simpa only [linkNeighborhood, embed_lowerSite_parity] using
    gaugeFix_local_le length length_conjugate U hB (lowerSite l.1) (parity l.1) l.2

/-! ## The rooted forest and its fixed coordinates -/

/-- The last edge of an increasing coordinate path to a parity corner. -/
def IsTree (l : Link 4 (doubleIndex n)) : Prop :=
  parity l.1 l.2 = 0 ∧ ∀ ν : Fin 4, l.2 < ν → parity l.1 ν = 0

namespace Cell
open WilsonMaxwellBlock.Cell

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem transport_tree (U : Field E) (b : Corner) (μ : Fin 4)
    (h0 : b μ = 0) (hh : ∀ ν : Fin 4, μ < ν → b ν = 0) :
    transport U (next (corner b) μ) = transport U (corner b) * U (corner b) μ := by
  have h1 := hh 1
  have h2 := hh 2
  have h3 := hh 3
  have hvec : b = ![b 0, b 1, b 2, b 3] := by ext i; fin_cases i <;> rfl
  rw [hvec] at h0 h1 h2 h3 ⊢
  generalize b 0 = a at h0 h1 h2 h3 ⊢
  generalize b 1 = c at h0 h1 h2 h3 ⊢
  generalize b 2 = e at h0 h1 h2 h3 ⊢
  generalize b 3 = f at h0 h1 h2 h3 ⊢
  clear hh hvec b
  fin_cases a <;> fin_cases c <;> fin_cases e <;> fin_cases f <;> fin_cases μ <;>
    norm_num [transport, corner, next, pathOrigin, Fin.ext_iff, Fin.lt_def, Fin.le_def] at * <;>
      group <;> rfl

end Cell

theorem gaugeFix_tree (U : Link 4 (doubleIndex n) → E) (l : Link 4 (doubleIndex n))
    (hl : IsTree l) : gaugeFix U l = 1 := by
  rcases l with ⟨x, μ⟩
  obtain ⟨⟨y,b⟩, rfl⟩ := (siteEquiv n).surjective x
  change parity (embed y (WilsonMaxwellBlock.Cell.corner b)) μ = 0 ∧
    (∀ ν : Fin 4, μ < ν → parity (embed y (WilsonMaxwellBlock.Cell.corner b)) ν = 0) at hl
  simp only [embed_corner_parity] at hl
  change gaugeFix U (embed y (WilsonMaxwellBlock.Cell.corner b), μ) = 1
  rw [gaugeFix_cell, Cell.transport_tree _ b μ hl.1 hl.2, mul_inv_cancel]

theorem pathSite_isTree (x : Site 4 (doubleIndex n)) (μ : Fin 4) : IsTree (pathSite x μ, μ) := by
  obtain ⟨⟨y,b⟩, rfl⟩ := (siteEquiv n).surjective x
  change IsTree (pathSite (embed y (WilsonMaxwellBlock.Cell.corner b)) μ, μ)
  rw [pathSite_embed]
  have hne (i : Fin 4) : WilsonMaxwellBlock.Cell.corner b i ≠ 2 := by
    intro h
    have hv := congrArg Fin.val h
    rw [WilsonMaxwellBlock.Cell.corner_apply] at hv
    have hi := (b i).isLt
    norm_num at hv
    omega
  constructor
  · apply Fin.ext
    simp [parity_embed, WilsonMaxwellBlock.Cell.pathOrigin_apply, hne]
  · intro ν hν
    apply Fin.ext
    simp [parity_embed, WilsonMaxwellBlock.Cell.pathOrigin_apply, hne,
      not_lt.mpr (le_of_lt hν)]

/-- The gauge depends only on the original tree variables. This dependency
is what permits conditional Haar translations of all remaining variables. -/
theorem coordinateGauge_congr (U V : Link 4 (doubleIndex n) → E)
    (h : ∀ l, IsTree l → U l = V l) : coordinateGauge U = coordinateGauge V := by
  funext x
  have hf (μ : Fin 4) : pathFactor U x μ = pathFactor V x μ := by
    unfold pathFactor
    split_ifs
    · exact h _ (pathSite_isTree x μ)
    · rfl
  simp only [coordinateGauge, hf]

theorem coordinateGauge_eq_one (U : Link 4 (doubleIndex n) → E)
    (h : ∀ l, IsTree l → U l = 1) : coordinateGauge U = 1 := by
  funext x
  have hf (μ : Fin 4) : pathFactor U x μ = 1 := by
    unfold pathFactor
    split_ifs
    · exact h _ (pathSite_isTree x μ)
    · rfl
  simp only [coordinateGauge, hf, mul_one, Pi.one_apply]

@[simp] theorem gaugeFix_idempotent (U : Link 4 (doubleIndex n) → E) : gaugeFix (gaugeFix U) = gaugeFix U := by
  have hg := coordinateGauge_eq_one (gaugeFix U) (gaugeFix_tree U)
  change WilsonDyadicGeometry.gaugeAct (coordinateGauge (gaugeFix U)) (gaugeFix U) = gaugeFix U
  rw [hg]
  funext l
  simp only [WilsonDyadicGeometry.gaugeAct, Pi.one_apply, one_mul, inv_one, mul_one]

@[simp] theorem parity_doubleSite (y : Site 4 n) : parity (doubleSite y) = 0 := by
  funext i
  apply Fin.ext
  simp [parity, doubleSite, val_doubleCoordinate]

theorem isTree_first (l : Link 4 n) : IsTree (blockEdge l 0) := by
  rw [blockEdge_zero]
  simp [IsTree]

theorem not_isTree_second (l : Link 4 n) : ¬IsTree (blockEdge l 1) := by
  intro h
  have hv := congrArg Fin.val h.1
  change ((blockEdge l 1).1 l.2).val % 2 = 0 at hv
  rw [val_blockEdge_direction] at hv
  norm_num at hv

/-! ## Comparison of fields with the same retained configuration -/

lemma cellField_rooted (U : Link 4 (doubleIndex n) → E)
    (hU : ∀ l, IsTree l → U l=1) (y : Site 4 n) : Cell.Rooted (cellField U y) := by
  intro v μ hμ hh
  apply hU
  have hz (i : Fin 4) (hi : v i≠1) : parity (embed y v) i=0 := by
    apply Fin.ext
    rw [parity_embed]
    have hv := (v i).isLt
    have hn : (v i).val≠1 := by intro h;apply hi;exact Fin.ext h
    norm_num
    omega
  exact ⟨hz μ hμ,fun ν hν => hz ν (hh ν hν)⟩

lemma sum_cornerFace_sq_le (δ : GroupSeminorm E) (U : Link 4 (doubleIndex n) → E)
    (b : WilsonMaxwellBlock.Cell.Corner) (μ ν : Fin 4) :
    (∑ y : Site 4 n, δ (Cell.face (cellField U y) (WilsonMaxwellBlock.Cell.corner b) μ ν)^2)
      ≤curvatureEnergy δ U := by
  have hb (i : Fin 4) : (WilsonMaxwellBlock.Cell.corner b i).val<2 := by
    rw [WilsonMaxwellBlock.Cell.corner_apply];exact (b i).isLt
  rcases lt_trichotomy μ ν with h | h | h
  · exact sum_cellFace_sq_le δ U _ μ ν h (hb μ) (hb ν)
  · subst ν
    have he (y : Site 4 n) : Cell.face (cellField U y) (WilsonMaxwellBlock.Cell.corner b) μ μ=1 := by
      unfold Cell.face;group
    simpa only [he,map_one_eq_zero,zero_pow (by decide : 2≠0),sum_const_zero] using curvatureEnergy_nonneg δ U
  · simp_rw [Cell.seminorm_face_swap δ _ _ ν μ]
    exact sum_cellFace_sq_le δ U _ ν μ h (hb ν) (hb μ)

/-- Uniform nonlinear coercivity in the rooted sector, without requiring the
seminorm to be invariant under conjugation. -/
theorem rooted_energy_le (δ : GroupSeminorm E) (U : Link 4 (doubleIndex n) → E)
    (hU : ∀ l, IsTree l → U l=1) (hB : ∀ l, δ (blockField U l)=0) :
    (∑ l : Link 4 (doubleIndex n), δ (U l)^2)≤6553600*curvatureEnergy δ U := by
  have hcell (b : WilsonMaxwellBlock.Cell.Corner) (μ : Fin 4) :
      (∑ y : Site 4 n, δ (U (embed y (WilsonMaxwellBlock.Cell.corner b),μ))^2)
        ≤102400*curvatureEnergy δ U := by
    calc
      _ ≤ ∑ y : Site 4 n, 400*∑ a : WilsonMaxwellBlock.Cell.Corner, ∑ ν : Fin 4, ∑ ρ : Fin 4,
          δ (Cell.face (cellField U y) (WilsonMaxwellBlock.Cell.corner a) ν ρ)^2 := by
        apply sum_le_sum
        intro y _
        exact Cell.rooted_sq_le δ (cellField U y) (cellField_rooted U hU y)
          (fun ν => by rw [cellField_block];exact hB (y,ν)) b μ
      _ = 400*∑ a : WilsonMaxwellBlock.Cell.Corner, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ y : Site 4 n,
          δ (Cell.face (cellField U y) (WilsonMaxwellBlock.Cell.corner a) ν ρ)^2 := by
        rw [←mul_sum,sum_comm]
        congr 1
        apply sum_congr rfl
        intro a _
        rw [sum_comm]
        apply sum_congr rfl
        intro ν _
        rw [sum_comm]
      _ ≤400*∑ _a : WilsonMaxwellBlock.Cell.Corner, ∑ _ν : Fin 4, ∑ _ρ : Fin 4,
          curvatureEnergy δ U := by
        gcongr with a _ ν _ ρ _
        exact sum_cornerFace_sq_le δ U a ν ρ
      _ = _ := by norm_num [Fintype.card_fun];ring
  rw [Fintype.sum_prod_type,←Equiv.sum_comp (siteEquiv n)]
  simp only [Fintype.sum_prod_type,siteEquiv,Equiv.coe_fn_mk]
  rw [sum_comm]
  calc
    _ = ∑ b : WilsonMaxwellBlock.Cell.Corner, ∑ μ : Fin 4, ∑ y : Site 4 n,
        δ (U (embed y (WilsonMaxwellBlock.Cell.corner b),μ))^2 := by
      apply sum_congr rfl
      intro b _
      rw [sum_comm]
    _ ≤ ∑ _b : WilsonMaxwellBlock.Cell.Corner, ∑ _μ : Fin 4, 102400*curvatureEnergy δ U := by
      gcongr with b _ μ _
      exact hcell b μ
    _ = _ := by norm_num [Fintype.card_fun];ring

/-- Two rooted fine configurations with identical retained links are controlled
by the difference of their plaquette holonomies, at every background. -/
theorem rooted_pair_energy_le (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g*U*g⁻¹)=δ U) (U V : Link 4 (doubleIndex n) → E)
    (hU : ∀ l, IsTree l → U l=1) (hV : ∀ l, IsTree l → V l=1)
    (hB : blockField U=blockField V) :
    (∑ l, δ (U l*(V l)⁻¹)^2)≤6553600*∑ p : Plaquette 4 (doubleIndex n),
      δ (holonomy (fun i => U (linkAt p i))*(holonomy (fun i => V (linkAt p i)))⁻¹)^2 := by
  let W : Link 4 (doubleIndex n) → E×E := fun l => (U l,V l)
  have ht : ∀ l, IsTree l → W l=1 := by
    intro l hl
    exact Prod.ext (hU l hl) (hV l hl)
  have hb : ∀ l, pairDifference δ hc (blockField W l)=0 := by
    intro l
    change δ (blockField U l*(blockField V l)⁻¹)=0
    rw [hB,mul_inv_cancel,map_one_eq_zero]
  exact rooted_energy_le (pairDifference δ hc) W ht hb


/-- The two-field comparison is local to one closed scale-two cell. The
right side contains only its elementary face holonomies. -/
theorem rooted_pair_local_sq_le (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U V : Link 4 (doubleIndex n) → E)
    (hU : ∀ l, IsTree l → U l = 1) (hV : ∀ l, IsTree l → V l = 1)
    (hB : blockField U = blockField V) (y : Site 4 n)
    (b : WilsonMaxwellBlock.Cell.Corner) (μ : Fin 4) :
    δ (U (embed y (WilsonMaxwellBlock.Cell.corner b), μ) *
      (V (embed y (WilsonMaxwellBlock.Cell.corner b), μ))⁻¹)^2 ≤
        400 * ∑ a : WilsonMaxwellBlock.Cell.Corner, ∑ ν : Fin 4, ∑ ρ : Fin 4,
          δ (Cell.face (cellField U y) (WilsonMaxwellBlock.Cell.corner a) ν ρ *
            (Cell.face (cellField V y) (WilsonMaxwellBlock.Cell.corner a) ν ρ)⁻¹)^2 := by
  let W : Link 4 (doubleIndex n) → E × E := fun l => (U l, V l)
  have ht : ∀ l, IsTree l → W l = 1 := fun l hl => Prod.ext (hU l hl) (hV l hl)
  have hb : ∀ ν, pairDifference δ hc (Cell.block (cellField W y) ν) = 0 := by
    intro ν
    rw [cellField_block]
    change δ (blockField U (y, ν) * (blockField V (y, ν))⁻¹) = 0
    rw [hB, mul_inv_cancel, map_one_eq_zero]
  exact Cell.rooted_sq_le (pairDifference δ hc) (cellField W y)
    (cellField_rooted W ht y) hb b μ

section TangentComparison
open Filter
open scoped Topology

lemma sum_sq_deriv_le_of_sum_sq_sub_le {I J F G : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : I → ℝ → F) (g : J → ℝ → G) (a : I → F) (b : J → G) (C : ℝ)
    (hf : ∀ i, HasDerivAt (f i) (a i) 0) (hg : ∀ j, HasDerivAt (g j) (b j) 0)
    (h : ∀ t : ℝ, (∑ i, ‖f i t-f i 0‖^2)≤C*∑ j, ‖g j t-g j 0‖^2) :
    (∑ i, ‖a i‖^2)≤C*∑ j, ‖b j‖^2 := by
  have ha : Tendsto (fun t => ∑ i, ‖slope (f i) 0 t‖^2) (𝓝[≠] (0 : ℝ))
      (𝓝 (∑ i, ‖a i‖^2)) :=
    tendsto_finsetSum _ (fun i _ => (hf i).tendsto_slope.norm.pow 2)
  have hb : Tendsto (fun t => C*∑ j, ‖slope (g j) 0 t‖^2) (𝓝[≠] (0 : ℝ))
      (𝓝 (C*∑ j, ‖b j‖^2)) :=
    tendsto_const_nhds.mul (tendsto_finsetSum _ (fun j _ => (hg j).tendsto_slope.norm.pow 2))
  apply le_of_tendsto_of_tendsto ha hb
  apply Filter.Eventually.of_forall
  intro t
  have ht := mul_le_mul_of_nonneg_left (h t) (sq_nonneg ‖t⁻¹‖)
  simpa only [slope,vsub_eq_sub,sub_zero,norm_smul,mul_pow,←mul_sum,mul_left_comm] using ht

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot

/-- The differential of the holonomy map is uniformly coercive along the
rooted fiber at every retained background. This does not assert positivity
of the Wilson action Hessian, which also has a curvature remainder. -/
theorem rooted_tangent_energy_le (n : ℕ)
    (U : ℝ → Link 4 (doubleIndex n) → SU2)
    (A : Link 4 (doubleIndex n) → Matrix (Fin 2) (Fin 2) ℂ)
    (B : Plaquette 4 (doubleIndex n) → Matrix (Fin 2) (Fin 2) ℂ)
    (htree : ∀ t l, IsTree l → U t l=1)
    (hblock : ∀ t, blockField (U t)=blockField (U 0))
    (hA : ∀ l, HasDerivAt (fun t => (U t l).val) (A l) 0)
    (hB : ∀ p, HasDerivAt (fun t => (holonomy (fun i => U t (linkAt p i))).val) (B p) 0) :
    (∑ l, ‖A l‖^2)≤6553600*∑ p, ‖B p‖^2 := by
  apply sum_sq_deriv_le_of_sum_sq_sub_le
    (fun l t => (U t l).val) (fun p t => (holonomy (fun i => U t (linkAt p i))).val)
    A B 6553600 hA hB
  intro t
  simpa only [length_mul_inv] using rooted_pair_energy_le length length_conjugate
    (U t) (U 0) (htree t) (htree 0) (hblock t)


end TangentComparison

section Continuity
variable [TopologicalSpace E] [IsTopologicalGroup E]

@[fun_prop] theorem continuous_coordinateGauge (x : Site 4 (doubleIndex n)) :
    Continuous (fun U : Link 4 (doubleIndex n) → E => coordinateGauge U x) := by
  unfold coordinateGauge pathFactor
  split_ifs <;> fun_prop

@[fun_prop] theorem continuous_gaugeFix :
    Continuous (gaugeFix : (Link 4 (doubleIndex n) → E) → Link 4 (doubleIndex n) → E) := by
  apply continuous_pi
  intro l
  exact ((continuous_coordinateGauge l.1).mul (continuous_apply l)).mul
    (continuous_coordinateGauge (l.1 + step l.2)).inv

end Continuity

open scoped Matrix.Norms.Elementwise in
/-- The nonlinear coordinate gauge differentiates to the already proved
additive coordinate-path potential. -/
theorem hasDerivAt_coordinateGauge (U : ℝ → Link 4 (doubleIndex n) → SU2)
    (A : Link 4 (doubleIndex n) → Matrix (Fin 2) (Fin 2) ℂ)
    (hzero : ∀ l, U 0 l = 1)
    (hderiv : ∀ l, HasDerivAt (fun t => (U t l).val) (A l) 0)
    (x : Site 4 (doubleIndex n)) :
    HasDerivAt (fun t => (coordinateGauge (U t) x).val) (gaugePotential A x) 0 := by
  have hd (μ : Fin 4) : HasDerivAt (fun t => (pathFactor (U t) x μ).val)
      (if parity x μ = 1 then A (pathSite x μ, μ) else 0) 0 := by
    unfold pathFactor
    split_ifs
    · exact hderiv _
    · exact hasDerivAt_const_matrix 1 0
  have hz (μ : Fin 4) : (pathFactor (U 0) x μ).val = 1 := by
    simp [pathFactor, hzero]
  have h := hasDerivAt_matrix_mul
    (hasDerivAt_matrix_mul (hasDerivAt_matrix_mul (hd 0) (hd 1)) (hd 2)) (hd 3)
  simp only [hz, mul_one, one_mul] at h
  simpa only [coordinateGauge, Submonoid.coe_mul, gaugePotential, Fin.sum_univ_four] using h

open scoped Matrix.Norms.Elementwise in
theorem hasDerivAt_gaugeFix (U : ℝ → Link 4 (doubleIndex n) → SU2)
    (A : Link 4 (doubleIndex n) → Matrix (Fin 2) (Fin 2) ℂ)
    (hzero : ∀ l, U 0 l = 1)
    (hderiv : ∀ l, HasDerivAt (fun t => (U t l).val) (A l) 0)
    (l : Link 4 (doubleIndex n)) :
    HasDerivAt (fun t => (gaugeFix (U t) l).val)
      (A l - gradient (gaugePotential A) l) 0 := by
  exact hasDerivAt_gaugeAct_identity U (fun t => coordinateGauge (U t)) A (gaugePotential A)
    hzero (fun x => by simp [coordinateGauge, pathFactor, hzero]) hderiv
    (hasDerivAt_coordinateGauge U A hzero hderiv) l

theorem faceSlot_injective_base (b : WilsonMaxwellBlock.Cell.Corner) (μ ν : Fin 4) (j : Fin 2)
    (y z : Site 4 n) (p : Plaquette 4 (doubleIndex n))
    (hy : faceSlot y b μ ν j = some p) (hz : faceSlot z b μ ν j = some p) : y = z := by
  unfold faceSlot at hy hz
  split_ifs at hy hz <;> simp only [Option.some.injEq, reduceCtorEq] at hy hz
  all_goals exact embed_injective _ (congrArg Prod.fst (hy.trans hz.symm))

theorem exists_faceSlot_of_mem (l : Link 4 (doubleIndex n)) (p : Plaquette 4 (doubleIndex n))
    (hp : p ∈ linkNeighborhood l) :
    ∃ i : Fin 4 × Fin 2, faceSlot (lowerSite l.1) (parity l.1) l.2 i.1 i.2 = some p := by
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
  exact ⟨i, by simpa using hi⟩

/-- A plaquette enters at most 512 of the controlled link neighborhoods,
independently of the volume. -/
theorem neighborhood_incidence_le (p : Plaquette 4 (doubleIndex n)) :
    Fintype.card {l : Link 4 (doubleIndex n) // p ∈ linkNeighborhood l} ≤ 512 := by
  let X := {l : Link 4 (doubleIndex n) // p ∈ linkNeighborhood l}
  let slot (l : X) : Fin 4 × Fin 2 := Classical.choose (exists_faceSlot_of_mem l.val p l.property)
  have hs (l : X) : faceSlot (lowerSite l.val.1) (parity l.val.1) l.val.2
      (slot l).1 (slot l).2 = some p := Classical.choose_spec (exists_faceSlot_of_mem l.val p l.property)
  let f (l : X) : WilsonMaxwellBlock.Cell.Corner × Fin 4 × (Fin 4 × Fin 2) :=
    (parity l.val.1, l.val.2, slot l)
  have hf : Function.Injective f := by
    intro a b h
    have hp : parity a.val.1 = parity b.val.1 := congrArg Prod.fst h
    have hd : a.val.2 = b.val.2 := congrArg (fun v => v.2.1) h
    have hi : slot a = slot b := congrArg (fun v => v.2.2) h
    have hz : faceSlot (lowerSite b.val.1) (parity a.val.1) a.val.2
        (slot a).1 (slot a).2 = some p := by rw [hp, hd, hi]; exact hs b
    have hb := faceSlot_injective_base (parity a.val.1) a.val.2 (slot a).1 (slot a).2
      (lowerSite a.val.1) (lowerSite b.val.1) p (hs a) hz
    apply Subtype.ext
    apply Prod.ext
    · calc
        a.val.1 = embed (lowerSite a.val.1) (WilsonMaxwellBlock.Cell.corner (parity a.val.1)) :=
          (embed_lowerSite_parity _).symm
        _ = embed (lowerSite b.val.1) (WilsonMaxwellBlock.Cell.corner (parity b.val.1)) := by rw [hb, hp]
        _ = b.val.1 := embed_lowerSite_parity _
    · exact hd
  simpa [X, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

/-! ## Curvature under exact scale-two blocking -/

section CoarseCurvature
variable {d : ℕ}

/-- The four elementary fine plaquettes tiling one ordered coarse plaquette. -/
def blockPlaquetteTile (p : Plaquette d n) (i : Fin 2 × Fin 2) : Plaquette d (doubleIndex n) :=
  (doubleSite p.1+(if i.1=1 then step p.2.1.1 else 0)+
    (if i.2=1 then step p.2.1.2 else 0),p.2)

theorem blockPlaquetteTile_eq_embed (p : Plaquette 4 n) (i : Fin 2 × Fin 2) :
    (blockPlaquetteTile p i).1=embed p.1 (WilsonMaxwellBlock.Cell.corner
      (fun k => if k=p.2.1.1 then i.1 else if k=p.2.1.2 then i.2 else 0)) := by
  have hμν : p.2.1.1≠p.2.1.2 := ne_of_lt p.2.2
  rcases i with ⟨i,j⟩
  funext k
  by_cases hμ : k=p.2.1.1
  · subst k
    fin_cases i <;> fin_cases j <;>
      simp [blockPlaquetteTile,embed,WilsonMaxwellBlock.Cell.corner_apply,doubleSite,step,hμν]
  · by_cases hν : k=p.2.1.2
    · subst k
      fin_cases i <;> fin_cases j <;>
        simp [blockPlaquetteTile,embed,WilsonMaxwellBlock.Cell.corner_apply,doubleSite,step,hμν.symm]
    · fin_cases i <;> fin_cases j <;>
        simp [blockPlaquetteTile,embed,WilsonMaxwellBlock.Cell.corner_apply,doubleSite,step,hμ,hν]

theorem blockPlaquetteTile_injective : Function.Injective
    (fun pi : Plaquette 4 n × (Fin 2 × Fin 2) => blockPlaquetteTile pi.1 pi.2) := by
  rintro ⟨⟨x,a⟩,i⟩ ⟨⟨y,b⟩,j⟩ h
  have hab : a=b := congrArg Prod.snd h
  subst b
  have hxy := congrArg Prod.fst h
  rw [blockPlaquetteTile_eq_embed,blockPlaquetteTile_eq_embed] at hxy
  have he : (x,(fun k : Fin 4 => if k=a.1.1 then i.1 else if k=a.1.2 then i.2 else 0))=
      (y,(fun k : Fin 4 => if k=a.1.1 then j.1 else if k=a.1.2 then j.2 else 0)) :=
    (siteEquiv n).injective hxy
  have hx : x=y := congrArg Prod.fst he
  have hb := congrArg Prod.snd he
  have hμν : a.1.1≠a.1.2 := ne_of_lt a.2
  have hi : i.1=j.1 := by simpa only [ite_true] using congrFun hb a.1.1
  have hj : i.2=j.2 := by simpa only [hμν.symm,ite_false,ite_true] using congrFun hb a.1.2
  exact Prod.ext (Prod.ext hx rfl) (Prod.ext hi hj)

theorem sum_blockPlaquetteTile_le (f : Plaquette 4 (doubleIndex n) → ℝ) (hf : ∀p,0≤f p) :
    (∑p : Plaquette 4 n,∑i : Fin 2 × Fin 2,f (blockPlaquetteTile p i)) ≤ ∑p,f p := by
  have h : (∑pi : Plaquette 4 n × (Fin 2 × Fin 2),f (blockPlaquetteTile pi.1 pi.2))≤∑p,f p := by
    apply Finset.sum_le_sum_of_injOn (fun pi : Plaquette 4 n × (Fin 2 × Fin 2) => blockPlaquetteTile pi.1 pi.2)
    · exact fun a _ b _ h => blockPlaquetteTile_injective h
    · exact fun _ _ => Finset.mem_univ _
    · exact fun _ _ => le_rfl
    · exact fun p _ _ => hf p
  simpa only [Fintype.sum_prod_type] using h

/-- Exact noncommutative tiling of the scale-two plaquette. The conjugating
paths are retained in their original order. -/
theorem holonomy_blockField (U : Link d (doubleIndex n) → E) (p : Plaquette d n) :
    holonomy (fun i => blockField U (linkAt p i))=
      let a := U (doubleSite p.1,p.2.1.1)
      let b := U (doubleSite p.1,p.2.1.2)
      let c := U (doubleSite p.1+step p.2.1.2,p.2.1.1)
      (a*holonomy (fun i => U (linkAt (blockPlaquetteTile p (1,0)) i))*a⁻¹)*
      holonomy (fun i => U (linkAt (blockPlaquetteTile p (0,0)) i))*
      ((b*c)*holonomy (fun i => U (linkAt (blockPlaquetteTile p (1,1)) i))*(b*c)⁻¹)*
      (b*holonomy (fun i => U (linkAt (blockPlaquetteTile p (0,1)) i))*b⁻¹) := by
  simp only [holonomy,linkAt,blockField,blockEdge_zero,blockEdge_one,
    blockPlaquetteTile,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,
    Function.comp_apply,Matrix.cons_val_succ,ite_true,ite_false,zero_ne_one,
    add_zero,doubleSite_add,doubleSite_step]
  simp only [add_comm,add_left_comm]
  group

/-- Gauge-invariant coarse curvature is bounded by the four physical fine
curvatures, with a constant independent of the torus size and background. -/
theorem seminorm_holonomy_blockField_le (δ : GroupSeminorm E)
    (hc : ∀g U,δ (g*U*g⁻¹)=δ U) (U : Link d (doubleIndex n) → E) (p : Plaquette d n) :
    δ (holonomy (fun i => blockField U (linkAt p i)))≤
      ∑j : Fin 2 × Fin 2,δ (holonomy (fun i => U (linkAt (blockPlaquetteTile p j) i))) := by
  rw [holonomy_blockField]
  dsimp only
  let a := U (doubleSite p.1,p.2.1.1)
  let b := U (doubleSite p.1,p.2.1.2)
  let c := U (doubleSite p.1+step p.2.1.2,p.2.1.1)
  let h (j : Fin 2 × Fin 2) := holonomy (fun i => U (linkAt (blockPlaquetteTile p j) i))
  have h1 := map_mul_le_add δ (a*h (1,0)*a⁻¹) (h (0,0))
  have h2 := map_mul_le_add δ ((a*h (1,0)*a⁻¹)*h (0,0)) ((b*c)*h (1,1)*(b*c)⁻¹)
  have h3 := map_mul_le_add δ (((a*h (1,0)*a⁻¹)*h (0,0))*((b*c)*h (1,1)*(b*c)⁻¹)) (b*h (0,1)*b⁻¹)
  simp only [hc] at h1 h2 h3
  change δ (((a*h (1,0)*a⁻¹)*h (0,0))*((b*c)*h (1,1)*(b*c)⁻¹)*(b*h (0,1)*b⁻¹))≤∑j,δ (h j)
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two]
  linarith


theorem seminorm_holonomy_blockField_sq_le (δ : GroupSeminorm E)
    (hc : ∀g U,δ (g*U*g⁻¹)=δ U) (U : Link d (doubleIndex n) → E) (p : Plaquette d n) :
    δ (holonomy (fun i => blockField U (linkAt p i)))^2≤
      4*∑j : Fin 2 × Fin 2,δ (holonomy (fun i => U (linkAt (blockPlaquetteTile p j) i)))^2 := by
  have h := seminorm_holonomy_blockField_le δ hc U p
  have hn := apply_nonneg δ (holonomy (fun i => blockField U (linkAt p i)))
  have hs := sq_sum_le_card_mul_sum_sq (s:=Finset.univ)
    (f:=fun j : Fin 2 × Fin 2 => δ (holonomy (fun i => U (linkAt (blockPlaquetteTile p j) i))))
  norm_num only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at hs
  exact ((sq_le_sq₀ hn (hn.trans h)).mpr h).trans hs

theorem potential_holonomy_blockField_le (U : Link d (doubleIndex n) → SU2) (p : Plaquette d n) :
    SU2WilsonBlockIntegration.potential (holonomy (fun i => blockField U (linkAt p i)))≤
      4*∑j : Fin 2 × Fin 2,SU2WilsonBlockIntegration.potential
        (holonomy (fun i => U (linkAt (blockPlaquetteTile p j) i))) := by
  have h := seminorm_holonomy_blockField_sq_le length length_conjugate U p
  simp only [length_sq_potential,←Finset.mul_sum] at h
  linarith

end CoarseCurvature

/-- A cellwise reference lift of the retained coarse links. It records the
coarse contribution left by the ordered path comparison. -/
def referenceLift (c : Link 4 n → E) (l : Link 4 (doubleIndex n)) : E :=
  if parity l.1 l.2 = 1 then c (lowerSite l.1,l.2) else 1

@[simp] theorem referenceLift_embed (c : Link 4 n → E) (y : Site 4 n)
    (b : WilsonMaxwellBlock.Cell.Corner) (μ : Fin 4) :
    referenceLift c (embed y (WilsonMaxwellBlock.Cell.corner b),μ) =
      if b μ = 1 then c (y,μ) else 1 := by
  simp only [referenceLift, embed_corner_lowerSite, embed_corner_parity]

@[simp] theorem referenceLift_tree (c : Link 4 n → E) (l : Link 4 (doubleIndex n))
    (hl : IsTree l) : referenceLift c l=1 := by
  simp [referenceLift,hl.1]

@[simp] theorem blockField_referenceLift (c : Link 4 n → E) :
    blockField (referenceLift c)=c := by
  funext l
  have hp : parity (blockEdge l 1).1 l.2=1 := by
    apply Fin.ext
    change ((blockEdge l 1).1 l.2).val%2=1
    rw [val_blockEdge_direction]
    norm_num
  change referenceLift c (blockEdge l 0)*referenceLift c (blockEdge l 1)=c l
  rw [referenceLift_tree c _ (isTree_first l),one_mul]
  have hp' : parity (blockEdge l 1).1 (blockEdge l 1).2=1 := hp
  rw [referenceLift,ite_eq_left hp',blockEdge_one,lowerSite_add_step]
  simp only [parity_doubleSite,Pi.zero_apply,Fin.zero_ne_one,ite_false,add_zero,
    lowerSite_doubleSite]

@[simp] theorem gaugeFix_referenceLift (c : Link 4 n → E) :
    gaugeFix (referenceLift c)=referenceLift c := by
  rw [gaugeFix,coordinateGauge_eq_one _ (referenceLift_tree c)]
  funext l
  simp [WilsonDyadicGeometry.gaugeAct]

/-- The lift intertwines coarse gauge transformations with the gauge constant
on each parity cell. No small-link or trivial-holonomy hypothesis is used. -/
theorem referenceLift_gaugeAct (g : Site 4 n → E) (c : Link 4 n → E) :
    referenceLift (gaugeAct g c)=
      gaugeAct (fun x => g (lowerSite x)) (referenceLift c) := by
  funext l
  by_cases hp : parity l.1 l.2=1
  · simp [referenceLift,WilsonDyadicGeometry.gaugeAct,hp,lowerSite_add_step]
  · simp [referenceLift,WilsonDyadicGeometry.gaugeAct,hp,lowerSite_add_step]

/-- The reference lift carries precisely the coarse curvature at the odd
corner plaquettes, including every periodic seam. -/
theorem holonomy_referenceLift (c : Link 4 n → E) (p : Plaquette 4 (doubleIndex n)) :
    holonomy (fun i => referenceLift c (linkAt p i))=
      if parity p.1 p.2.1.1=1 ∧ parity p.1 p.2.1.2=1 then
        holonomy (fun i => c (linkAt (lowerSite p.1,p.2) i)) else 1 := by
  have hμν : p.2.1.1≠p.2.1.2 := ne_of_lt p.2.2
  have hνμ := hμν.symm
  simp only [holonomy,linkAt,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,
    Matrix.cons_val_succ,referenceLift,parity_add_step_of_ne p.1 _ _ hνμ,
    parity_add_step_of_ne p.1 _ _ hμν,lowerSite_add_step]
  split_ifs <;> simp_all

private theorem sum_corner_pair_ones (μ ν : Fin 4) (h : μ≠ν) (a : ℝ) :
    (∑b : WilsonMaxwellBlock.Cell.Corner,if b μ=1 ∧ b ν=1 then a else 0)=4*a := by
  have hc : (Finset.univ.filter (fun b : WilsonMaxwellBlock.Cell.Corner => b μ=1 ∧ b ν=1)).card=4 := by
    fin_cases μ <;> fin_cases ν
    all_goals first | exact False.elim (h rfl) | decide
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const,hc,nsmul_eq_mul,Nat.cast_ofNat]

theorem sum_holonomy_referenceLift (c : Link 4 n → E) (F : E → ℝ) (hF : F 1=0) :
    (∑p : Plaquette 4 (doubleIndex n),F (holonomy (fun i => referenceLift c (linkAt p i))))=
      4*∑p : Plaquette 4 n,F (holonomy (fun i => c (linkAt p i))) := by
  rw [Fintype.sum_prod_type,←Equiv.sum_comp (siteEquiv n)]
  simp only [Fintype.sum_prod_type,siteEquiv,Equiv.coe_fn_mk,
    holonomy_referenceLift,embed_corner_lowerSite,embed_corner_parity,apply_ite,hF]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun p _ => sum_corner_pair_ones p.1.1 p.1.2 (ne_of_lt p.2) _)

/-- Arbitrary retained fields are compared with their coarse reference;
identity-fiber coercivity is not asserted uniformly around the identity. -/
theorem gaugeFix_relative_length_le (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Link 4 (doubleIndex n) → E)
    (y : Site 4 n) (b : WilsonMaxwellBlock.Cell.Corner) (μ : Fin 4) :
    δ (gaugeFix U (embed y (WilsonMaxwellBlock.Cell.corner b),μ) *
      (referenceLift (blockField U) (embed y (WilsonMaxwellBlock.Cell.corner b),μ))⁻¹) ≤
    ∑ ν : Fin 4, ∑ j : Fin 2, δ (Cell.faceTerm (cellField U y) b μ ν j) := by
  rw [gaugeFix_cell, referenceLift_embed, ← cellField_block]
  exact Cell.transport_relative_length_le δ hc (cellField U y) b μ

theorem gaugeFix_relative_sq_le (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Link 4 (doubleIndex n) → E)
    (y : Site 4 n) (b : WilsonMaxwellBlock.Cell.Corner) (μ : Fin 4) :
    δ (gaugeFix U (embed y (WilsonMaxwellBlock.Cell.corner b), μ) *
      (referenceLift (blockField U) (embed y (WilsonMaxwellBlock.Cell.corner b), μ))⁻¹)^2 ≤
      8 * ∑ ν : Fin 4, ∑ j : Fin 2, (δ (Cell.faceTerm (cellField U y) b μ ν j))^2 := by
  have h := gaugeFix_relative_length_le δ hc U y b μ
  have hs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun p : Fin 4 × Fin 2 => δ (Cell.faceTerm (cellField U y) b μ p.1 p.2))
  simp only [Fintype.sum_prod_type, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, show (4:ℝ)*2=8 by norm_num] at hs
  have hnonneg := apply_nonneg δ (gaugeFix U (embed y (WilsonMaxwellBlock.Cell.corner b), μ) *
      (referenceLift (blockField U) (embed y (WilsonMaxwellBlock.Cell.corner b), μ))⁻¹)
  exact ((sq_le_sq₀ hnonneg (hnonneg.trans h)).mpr h).trans hs

theorem sum_gaugeFix_relative_cell_sq_le (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Link 4 (doubleIndex n) → E)
    (b : WilsonMaxwellBlock.Cell.Corner) (μ : Fin 4) :
    (∑ y : Site 4 n, δ (gaugeFix U (embed y (WilsonMaxwellBlock.Cell.corner b), μ) *
      (referenceLift (blockField U) (embed y (WilsonMaxwellBlock.Cell.corner b), μ))⁻¹)^2) ≤
      64 * curvatureEnergy δ U := by
  calc
    _ ≤ ∑ y : Site 4 n, 8 * ∑ ν : Fin 4, ∑ j : Fin 2,
        (δ (Cell.faceTerm (cellField U y) b μ ν j))^2 :=
      Finset.sum_le_sum fun y _ => gaugeFix_relative_sq_le δ hc U y b μ
    _ = 8 * ∑ ν : Fin 4, ∑ j : Fin 2, ∑ y : Site 4 n,
        (δ (Cell.faceTerm (cellField U y) b μ ν j))^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro ν _
      rw [Finset.sum_comm]
    _ ≤ 8 * ∑ _ν : Fin 4, ∑ _j : Fin 2, curvatureEnergy δ U := by
      gcongr with ν _ j _
      exact sum_faceTerm_sq_le δ U b μ ν j
    _ = 64 * curvatureEnergy δ U := by simp; ring

/-- An actual group-valued coercive estimate, uniform over the fine torus.
No small-field or coupling hypothesis is used. -/
theorem gaugeFix_relative_energy_le (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Link 4 (doubleIndex n) → E) :
    (∑ l : Link 4 (doubleIndex n), δ (gaugeFix U l * (referenceLift (blockField U) l)⁻¹)^2) ≤
      4096 * curvatureEnergy δ U := by
  rw [Fintype.sum_prod_type]
  rw [← Equiv.sum_comp (siteEquiv n)]
  simp only [Fintype.sum_prod_type, siteEquiv, Equiv.coe_fn_mk]
  rw [Finset.sum_comm]
  calc
    _ = ∑ b : WilsonMaxwellBlock.Cell.Corner, ∑ μ : Fin 4, ∑ y : Site 4 n,
        δ (gaugeFix U (embed y (WilsonMaxwellBlock.Cell.corner b), μ) *
      (referenceLift (blockField U) (embed y (WilsonMaxwellBlock.Cell.corner b), μ))⁻¹)^2 := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
    _ ≤ ∑ _b : WilsonMaxwellBlock.Cell.Corner, ∑ _μ : Fin 4, 64 * curvatureEnergy δ U := by
      gcongr with b _ μ _
      exact sum_gaugeFix_relative_cell_sq_le δ hc U b μ
    _ = 4096 * curvatureEnergy δ U := by norm_num [Fintype.card_fun]; ring

/-- The finite curvature neighborhood needed to linearize one plaquette. -/
def plaquetteNeighborhood (p : Plaquette 4 (doubleIndex n)) : Finset (Plaquette 4 (doubleIndex n)) :=
  Finset.univ.biUnion (fun i : Fin 4 => linkNeighborhood (linkAt p i))

theorem card_plaquetteNeighborhood_le (p : Plaquette 4 (doubleIndex n)) :
    (plaquetteNeighborhood p).card ≤ 32 := by
  exact (Finset.card_biUnion_le_card_mul _ _ 8 (fun i _ => card_linkNeighborhood_le _)).trans
    (by norm_num)

theorem mem_plaquetteNeighborhood (p : Plaquette 4 (doubleIndex n)) (i : Fin 4)
    {q : Plaquette 4 (doubleIndex n)} (hq : q ∈ linkNeighborhood (linkAt p i)) :
    q ∈ plaquetteNeighborhood p := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hq⟩

theorem plaquetteNeighborhood_radius (p : Plaquette 4 (doubleIndex n))
    {q : Plaquette 4 (doubleIndex n)} (hq : q ∈ plaquetteNeighborhood p) :
    dist (linkAt p 0) (linkAt q 0) ≤ 3 := by
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hq
  have hnear := linkNeighborhood_radius (linkAt p i) q hi
  have hp : dist (linkAt p 0) (linkAt p i) ≤ 1 :=
    (Mettapedia.Combinatorics.PolymerGas.dist_le_polymerDiam
      (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩)
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).trans (diam_support_le p)
  linarith [dist_triangle (linkAt p 0) (linkAt p i) (linkAt q 0)]

theorem length_holonomy_gaugeFix (U : Link 4 (doubleIndex n) → SU2)
    (p : Plaquette 4 (doubleIndex n)) :
    length (holonomy (fun i => gaugeFix U (linkAt p i))) =
      length (holonomy (fun i => U (linkAt p i))) := by
  rw [gaugeFix, holonomy_gaugeAct, length_conjugate]

theorem potential_holonomy_gaugeFix (U : Link 4 (doubleIndex n) → SU2)
    (p : Plaquette 4 (doubleIndex n)) :
    SU2WilsonBlockIntegration.potential (holonomy (fun i => gaugeFix U (linkAt p i))) =
      SU2WilsonBlockIntegration.potential (holonomy (fun i => U (linkAt p i))) := by
  have h := congrArg (fun r : ℝ => r^2) (length_holonomy_gaugeFix U p)
  simp only [length_sq_potential] at h
  linarith

/-- Local gauge-invariant curvature smallness controls a gauge-fixed link. -/
theorem norm_gaugeFix_le_of_curvature (U : Link 4 (doubleIndex n) → SU2)
    (hB : blockField U = 1) (l : Link 4 (doubleIndex n)) {r : ℝ} (hr : 0 ≤ r)
    (hsmall : ∀ p ∈ linkNeighborhood l,
      ‖(holonomy (fun i => U (linkAt p i))).val-1‖^2 ≤ r^2/512) :
    ‖(gaugeFix U l).val-1‖ ≤ r := by
  have h := su2_gaugeFix_local_le U hB l
  have hs : (∑ p ∈ linkNeighborhood l, ‖(holonomy (fun i => U (linkAt p i))).val-1‖^2) ≤
      8*(r^2/512) := by
    calc
      _ ≤ ∑ _p ∈ linkNeighborhood l, r^2/512 := Finset.sum_le_sum hsmall
      _ = ((linkNeighborhood l).card : ℝ)*(r^2/512) := by simp
      _ ≤ 8*(r^2/512) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_linkNeighborhood_le l) (by positivity)
  nlinarith [norm_nonneg ((gaugeFix U l).val-1)]

open LocalRemainder in
/-- The cubic Wilson remainder now requires only local curvature smallness,
not a gauge-dependent small-link hypothesis on the original configuration. -/
theorem gaugeFix_potential_quadratic_remainder (U : Link 4 (doubleIndex n) → SU2)
    (hB : blockField U = 1) (p : Plaquette 4 (doubleIndex n)) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hsmall : ∀ q ∈ plaquetteNeighborhood p,
      ‖(holonomy (fun i => U (linkAt q i))).val-1‖^2 ≤ r^2/512) :
    |SU2WilsonBlockIntegration.potential (holonomy (fun i => U (linkAt p i))) -
      (1/4:ℝ)*matrixSquare (linearPlaquette (fun i => gaugeFix U (linkAt p i)))| ≤
      (273/4:ℝ)*r^3 := by
  rw [← potential_holonomy_gaugeFix U p]
  apply potential_quadratic_remainder _ hr0 hr1
  intro i
  exact norm_gaugeFix_le_of_curvature U hB (linkAt p i) hr0
    (fun q hq => hsmall q (mem_plaquetteNeighborhood p i hq))

/-- The same local curvature bound controls deviation from the actual retained
reference on every nonlinear fiber. -/
theorem gaugeFix_relative_local_le (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Link 4 (doubleIndex n) → E)
    (l : Link 4 (doubleIndex n)) :
    δ (gaugeFix U l * (referenceLift (blockField U) l)⁻¹)^2 ≤
      64 * ∑ p ∈ linkNeighborhood l, δ (holonomy (fun i => U (linkAt p i)))^2 := by
  let y := lowerSite l.1
  let b := parity l.1
  have h : δ (gaugeFix U l * (referenceLift (blockField U) l)⁻¹) ≤
      ∑ ν : Fin 4, ∑ j : Fin 2, δ (Cell.faceTerm (cellField U y) b l.2 ν j) := by
    simpa only [y,b,embed_lowerSite_parity] using gaugeFix_relative_length_le δ hc U y b l.2
  have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun p : Fin 4 × Fin 2 => δ (Cell.faceTerm (cellField U y) b l.2 p.1 p.2))
  simp only [Fintype.sum_prod_type, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, show (4:ℝ)*2=8 by norm_num] at hsq
  have hnonneg := apply_nonneg δ (gaugeFix U l * (referenceLift (blockField U) l)⁻¹)
  apply (((sq_le_sq₀ hnonneg (hnonneg.trans h)).mpr h).trans hsq).trans
  calc
    _ ≤ 8 * ∑ _ν : Fin 4, ∑ _j : Fin 2,
        ∑ p ∈ linkNeighborhood l, δ (holonomy (fun i => U (linkAt p i)))^2 := by
      gcongr with ν _ j _
      exact faceTerm_sq_le_neighborhood δ U y b l.2 ν j
    _ = _ := by simp; ring

/-- Curvature controls the fluctuation; the retained reference is paid
separately in the chosen coarse-anchor frame. -/
theorem norm_gaugeFix_le_of_reference (U : Link 4 (doubleIndex n) → SU2)
    (l : Link 4 (doubleIndex n)) {r s : ℝ} (hr : 0 ≤ r)
    (hsmall : ∀ p ∈ linkNeighborhood l,
      ‖(holonomy (fun i => U (linkAt p i))).val-1‖^2 ≤ r^2/512)
    (href : ‖(referenceLift (blockField U) l).val-1‖ ≤ s) :
    ‖(gaugeFix U l).val-1‖ ≤ r+s := by
  have h := gaugeFix_relative_local_le length length_conjugate U l
  have hsum : (∑ p ∈ linkNeighborhood l,
      length (holonomy (fun i => U (linkAt p i)))^2) ≤ 8*(r^2/512) := by
    calc
      _ ≤ ∑ _p ∈ linkNeighborhood l, r^2/512 := Finset.sum_le_sum hsmall
      _ = ((linkNeighborhood l).card : ℝ)*(r^2/512) := by simp
      _ ≤ 8*(r^2/512) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_linkNeighborhood_le l) (by positivity)
  have hres : length (gaugeFix U l * (referenceLift (blockField U) l)⁻¹) ≤ r := by
    nlinarith [apply_nonneg length (gaugeFix U l * (referenceLift (blockField U) l)⁻¹)]
  have ht := seminorm_triangle length (gaugeFix U l) (referenceLift (blockField U) l) 1
  simp only [inv_one,mul_one] at ht
  change length (gaugeFix U l) ≤ r+s
  change length (referenceLift (blockField U) l) ≤ s at href
  linarith

open LocalRemainder in
/-- A precise local background condition for the nonlinear Taylor estimate.
No smallness of the reference field is inferred from curvature alone. -/
theorem gaugeFix_potential_quadratic_remainder_of_reference
    (U : Link 4 (doubleIndex n) → SU2) (p : Plaquette 4 (doubleIndex n)) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s ≤ 1)
    (hsmall : ∀ q ∈ plaquetteNeighborhood p,
      ‖(holonomy (fun i => U (linkAt q i))).val-1‖^2 ≤ r^2/512)
    (href : ∀ i, ‖(referenceLift (blockField U) (linkAt p i)).val-1‖ ≤ s) :
    |SU2WilsonBlockIntegration.potential (holonomy (fun i => U (linkAt p i))) -
      (1/4:ℝ)*matrixSquare (linearPlaquette (fun i => gaugeFix U (linkAt p i)))| ≤
      (273/4:ℝ)*(r+s)^3 := by
  rw [← potential_holonomy_gaugeFix U p]
  apply potential_quadratic_remainder _ (add_nonneg hr hs) hrs
  intro i
  exact norm_gaugeFix_le_of_reference U (linkAt p i) hr
    (fun q hq => hsmall q (mem_plaquetteNeighborhood p i hq)) (href i)

end Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge
