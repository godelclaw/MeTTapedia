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

/-- The rooted comparison retains the coarse-link source. -/
theorem rooted_energy_le_with_block (δ : GroupSeminorm E)
    (U : Link 4 (doubleIndex n) → E) (hU : ∀l,IsTree l → U l=1) :
    (∑l : Link 4 (doubleIndex n),δ (U l)^2)≤6553600*curvatureEnergy δ U+
      25600*∑l : Link 4 n,δ (blockField U l)^2 := by
  have hfaces : (∑y : Site 4 n,∑a : WilsonMaxwellBlock.Cell.Corner,∑ν : Fin 4,∑ρ : Fin 4,
      δ (Cell.face (cellField U y) (WilsonMaxwellBlock.Cell.corner a) ν ρ)^2)≤256*curvatureEnergy δ U := by
    calc
      _ =∑a : WilsonMaxwellBlock.Cell.Corner,∑ν : Fin 4,∑ρ : Fin 4,∑y : Site 4 n,
          δ (Cell.face (cellField U y) (WilsonMaxwellBlock.Cell.corner a) ν ρ)^2 := by
        rw [sum_comm]
        apply sum_congr rfl
        intro a _
        rw [sum_comm]
        apply sum_congr rfl
        intro ν _
        rw [sum_comm]
      _ ≤∑_a : WilsonMaxwellBlock.Cell.Corner,∑_ν : Fin 4,∑_ρ : Fin 4,
          curvatureEnergy δ U := by
        gcongr with a _ ν _ ρ _
        exact sum_cornerFace_sq_le δ U a ν ρ
      _ =_ :=by norm_num [Fintype.card_fun];ring
  have hblocks : (∑y : Site 4 n,∑ν : Fin 4,δ (Cell.block (cellField U y) ν)^2)=
      ∑l : Link 4 n,δ (blockField U l)^2 :=by
    simp only [cellField_block,Fintype.sum_prod_type]
  have hcell (b : WilsonMaxwellBlock.Cell.Corner) (μ : Fin 4) :
      (∑y : Site 4 n,δ (U (embed y (WilsonMaxwellBlock.Cell.corner b),μ))^2)≤
        102400*curvatureEnergy δ U+400*∑l : Link 4 n,δ (blockField U l)^2 := by
    calc
      _ ≤∑y : Site 4 n,400*((∑a : WilsonMaxwellBlock.Cell.Corner,∑ν : Fin 4,∑ρ : Fin 4,
          δ (Cell.face (cellField U y) (WilsonMaxwellBlock.Cell.corner a) ν ρ)^2)+
          ∑ν : Fin 4,δ (Cell.block (cellField U y) ν)^2) :=
        sum_le_sum (fun y _ => Cell.rooted_sq_le_with_block δ (cellField U y)
          (cellField_rooted U hU y) b μ)
      _ =400*(∑y : Site 4 n,∑a : WilsonMaxwellBlock.Cell.Corner,∑ν : Fin 4,∑ρ : Fin 4,
          δ (Cell.face (cellField U y) (WilsonMaxwellBlock.Cell.corner a) ν ρ)^2)+
          400*(∑y : Site 4 n,∑ν : Fin 4,δ (Cell.block (cellField U y) ν)^2) := by
        rw [←mul_sum,sum_add_distrib,mul_add]
      _ ≤_ :=by rw [hblocks];linarith
  rw [Fintype.sum_prod_type,←Equiv.sum_comp (siteEquiv n)]
  simp only [Fintype.sum_prod_type,siteEquiv,Equiv.coe_fn_mk]
  rw [sum_comm]
  calc
    _ =∑b : WilsonMaxwellBlock.Cell.Corner,∑μ : Fin 4,∑y : Site 4 n,
        δ (U (embed y (WilsonMaxwellBlock.Cell.corner b),μ))^2 := by
      apply sum_congr rfl
      intro b _
      rw [sum_comm]
    _ ≤∑_b : WilsonMaxwellBlock.Cell.Corner,∑_μ : Fin 4,
        (102400*curvatureEnergy δ U+400*∑l : Link 4 n,δ (blockField U l)^2) := by
      gcongr with b _ μ _
      exact hcell b μ
    _ =_ :=by norm_num [Fintype.card_fun,Fintype.sum_prod_type];ring

theorem rooted_pair_energy_le_with_block (δ : GroupSeminorm E)
    (hc : ∀g U,δ (g*U*g⁻¹)=δ U) (U V : Link 4 (doubleIndex n) → E)
    (hU : ∀l,IsTree l → U l=1) (hV : ∀l,IsTree l → V l=1) :
    (∑l,δ (U l*(V l)⁻¹)^2)≤6553600*(∑p : Plaquette 4 (doubleIndex n),
      δ (holonomy (fun i => U (linkAt p i))*(holonomy (fun i => V (linkAt p i)))⁻¹)^2)+
      25600*∑l : Link 4 n,δ (blockField U l*(blockField V l)⁻¹)^2 :=
  rooted_energy_le_with_block (pairDifference δ hc) (fun l => (U l,V l))
    (fun l hl => Prod.ext (hU l hl) (hV l hl))

/-- A rooted retained link is the second fine link of its block. -/
theorem rooted_block_energy_le (δ : GroupSeminorm E)
    (U : Link 4 (doubleIndex n) → E) (hU : ∀l,IsTree l → U l=1) :
    (∑l : Link 4 n,δ (blockField U l)^2)≤∑l : Link 4 (doubleIndex n),δ (U l)^2 := by
  have he (l : Link 4 n) : blockField U l=U (blockEdge l 1) :=by
    change U (blockEdge l 0)*U (blockEdge l 1)=_
    rw [hU _ (isTree_first l),one_mul]
  simp_rw [he]
  apply Finset.sum_le_sum_of_injOn (fun l : Link 4 n => blockEdge l 1)
  · intro x _ y _ h
    exact congrArg Prod.fst (@blockEdge_injective 4 n (x,1) (y,1) h)
  · exact Finset.subset_univ _
  · intro l _
    exact le_rfl
  · intro l _ _
    exact sq_nonneg _

/-- Uniform nonlinear coercivity in the rooted sector, without requiring the
seminorm to be invariant under conjugation. -/
theorem rooted_energy_le (δ : GroupSeminorm E) (U : Link 4 (doubleIndex n) → E)
    (hU : ∀ l, IsTree l → U l=1) (hB : ∀ l, δ (blockField U l)=0) :
    (∑ l : Link 4 (doubleIndex n), δ (U l)^2)≤6553600*curvatureEnergy δ U := by
  simpa only [hB,zero_pow (by decide : 2≠0),sum_const_zero,mul_zero,add_zero] using
    rooted_energy_le_with_block δ U hU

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

section TwoScaleComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def blockPlaquetteBridge (p : Plaquette 4 n) : Link 4 (doubleIndex n) :=
  (doubleSite p.1+step p.2.1.2,p.2.1.1)

lemma rooted_holonomy_blockField (U : Link 4 (doubleIndex n) → E)
    (ht : ∀l,IsTree l → U l=1) (p : Plaquette 4 n) :
    holonomy (fun i => blockField U (linkAt p i))=
      holonomy (fun i => U (linkAt (blockPlaquetteTile p (1,0)) i))*
      holonomy (fun i => U (linkAt (blockPlaquetteTile p (0,0)) i))*
      (U (blockPlaquetteBridge p)*holonomy (fun i => U (linkAt (blockPlaquetteTile p (1,1)) i))*(U (blockPlaquetteBridge p))⁻¹)*
      holonomy (fun i => U (linkAt (blockPlaquetteTile p (0,1)) i)) := by
  have hfirst (μ : Fin 4) : U (doubleSite p.1,μ)=1 :=by
    exact ht _ (by simpa only [blockEdge_zero] using isTree_first (p.1,μ))
  rw [holonomy_blockField]
  simp only [hfirst,one_mul,inv_one,mul_one,blockPlaquetteBridge]

lemma length_rooted_block_curvature_pair_le (U V : Link 4 (doubleIndex n) → SU2)
    (hU : ∀l,IsTree l → U l=1) (hV : ∀l,IsTree l → V l=1)
    (p : Plaquette 4 n) :
    length (holonomy (fun i => blockField U (linkAt p i))*(holonomy (fun i => blockField V (linkAt p i)))⁻¹)≤
      (∑j : Fin 2×Fin 2,length (holonomy (fun i => U (linkAt (blockPlaquetteTile p j) i))*
        (holonomy (fun i => V (linkAt (blockPlaquetteTile p j) i)))⁻¹))+
      2*length (U (blockPlaquetteBridge p)*(V (blockPlaquetteBridge p))⁻¹)*
        length (holonomy (fun i => V (linkAt (blockPlaquetteTile p (1,1)) i))) := by
  let H (W : Link 4 (doubleIndex n) → SU2) (j : Fin 2×Fin 2):=
    holonomy (fun i => W (linkAt (blockPlaquetteTile p j) i))
  let c (W : Link 4 (doubleIndex n) → SU2):=W (blockPlaquetteBridge p)
  let δ:=pairDifference length length_conjugate
  have h1:=map_mul_le_add δ (H U (1,0),H V (1,0)) (H U (0,0),H V (0,0))
  have h2:=map_mul_le_add δ ((H U (1,0),H V (1,0))*(H U (0,0),H V (0,0)))
    (c U*H U (1,1)*(c U)⁻¹,c V*H V (1,1)*(c V)⁻¹)
  have h3:=map_mul_le_add δ
    (((H U (1,0),H V (1,0))*(H U (0,0),H V (0,0)))*
      (c U*H U (1,1)*(c U)⁻¹,c V*H V (1,1)*(c V)⁻¹)) (H U (0,1),H V (0,1))
  have hc:=length_conjugation_pair_le (c U) (c V) (H U (1,1)) (H V (1,1))
  rw [rooted_holonomy_blockField U hU,rooted_holonomy_blockField V hV]
  change length ((H U (1,0)*H U (0,0)*(c U*H U (1,1)*(c U)⁻¹)*H U (0,1))*
    (H V (1,0)*H V (0,0)*(c V*H V (1,1)*(c V)⁻¹)*H V (0,1))⁻¹)≤_
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two]
  change length ((H U (1,0)*H U (0,0))*(H V (1,0)*H V (0,0))⁻¹)≤
    length (H U (1,0)*(H V (1,0))⁻¹)+length (H U (0,0)*(H V (0,0))⁻¹) at h1
  change length ((H U (1,0)*H U (0,0)*(c U*H U (1,1)*(c U)⁻¹))*
    (H V (1,0)*H V (0,0)*(c V*H V (1,1)*(c V)⁻¹))⁻¹)≤
    length ((H U (1,0)*H U (0,0))*(H V (1,0)*H V (0,0))⁻¹)+
    length ((c U*H U (1,1)*(c U)⁻¹)*(c V*H V (1,1)*(c V)⁻¹)⁻¹) at h2
  change length ((H U (1,0)*H U (0,0)*(c U*H U (1,1)*(c U)⁻¹)*H U (0,1))*
    (H V (1,0)*H V (0,0)*(c V*H V (1,1)*(c V)⁻¹)*H V (0,1))⁻¹)≤
    length ((H U (1,0)*H U (0,0)*(c U*H U (1,1)*(c U)⁻¹))*
    (H V (1,0)*H V (0,0)*(c V*H V (1,1)*(c V)⁻¹))⁻¹)+
    length (H U (0,1)*(H V (0,1))⁻¹) at h3
  change _≤(length (H U (0,0)*(H V (0,0))⁻¹)+length (H U (0,1)*(H V (0,1))⁻¹)+
    (length (H U (1,0)*(H V (1,0))⁻¹)+length (H U (1,1)*(H V (1,1))⁻¹)))+
      2*length (c U*(c V)⁻¹)*length (H V (1,1))
  linarith

lemma blockPlaquetteBridge_eq (p : Plaquette 4 n) :
    blockPlaquetteBridge p=linkAt (blockPlaquetteTile p (0,0)) 2 := by
  simp [blockPlaquetteBridge,linkAt,blockPlaquetteTile]

theorem sum_blockPlaquetteBridge_le (f : Link 4 (doubleIndex n) → ℝ) (hf : ∀l,0≤f l) :
    (∑p : Plaquette 4 n,f (blockPlaquetteBridge p))≤16*∑l,f l := by
  calc
    _ ≤∑p : Plaquette 4 n,∑j : Fin 2×Fin 2,f (linkAt (blockPlaquetteTile p j) 2) := by
      apply sum_le_sum
      intro p _
      rw [blockPlaquetteBridge_eq]
      exact single_le_sum (fun j _ => hf (linkAt (blockPlaquetteTile p j) 2)) (mem_univ ((0,0) : Fin 2×Fin 2))
    _ ≤∑p : Plaquette 4 (doubleIndex n),f (linkAt p 2) :=
      sum_blockPlaquetteTile_le (fun p => f (linkAt p 2)) (fun p => hf _)
    _ ≤_ :=by convert! sum_linkAt_weight_le f hf (2 : Fin 4) using 1; norm_num

theorem rooted_block_pair_curvatureEnergy_le (U V : Link 4 (doubleIndex n) → SU2)
    (hU : ∀l,IsTree l → U l=1) (hV : ∀l,IsTree l → V l=1) {ρ : ℝ}
    (hρ : 0≤ρ) (hcurv : ∀p : Plaquette 4 n,
      U (blockPlaquetteBridge p)≠V (blockPlaquetteBridge p) → length (holonomy (fun i => V (linkAt (blockPlaquetteTile p (1,1)) i)))≤ρ) :
    (∑p : Plaquette 4 n,length
      (holonomy (fun i => blockField U (linkAt p i))*(holonomy (fun i => blockField V (linkAt p i)))⁻¹)^2)≤
      8*(∑p : Plaquette 4 (doubleIndex n),length
        (holonomy (fun i => U (linkAt p i))*(holonomy (fun i => V (linkAt p i)))⁻¹)^2)+
      128*ρ^2*∑l : Link 4 (doubleIndex n),length (U l*(V l)⁻¹)^2 := by
  let H (p : Plaquette 4 (doubleIndex n)):=length
    (holonomy (fun i => U (linkAt p i))*(holonomy (fun i => V (linkAt p i)))⁻¹)
  let D (l : Link 4 (doubleIndex n)):=length (U l*(V l)⁻¹)
  have hp (p : Plaquette 4 n) : length
      (holonomy (fun i => blockField U (linkAt p i))*(holonomy (fun i => blockField V (linkAt p i)))⁻¹)^2≤
      8*(∑j : Fin 2×Fin 2,H (blockPlaquetteTile p j)^2)+8*ρ^2*D (blockPlaquetteBridge p)^2 := by
    let s:=∑j : Fin 2×Fin 2,H (blockPlaquetteTile p j)
    let a:=D (blockPlaquetteBridge p)
    have ha : 0≤a :=apply_nonneg length _
    have hs : 0≤s :=sum_nonneg (fun j _ => apply_nonneg length _)
    have h:=length_rooted_block_curvature_pair_le U V hU hV p
    have hpay : a*length (holonomy (fun i => V (linkAt (blockPlaquetteTile p (1,1)) i)))≤a*ρ := by
      by_cases he : U (blockPlaquetteBridge p)=V (blockPlaquetteBridge p)
      · have haz : a=0 :=by
          dsimp only [a,D]
          rw [he,mul_inv_cancel,map_one_eq_zero]
        rw [haz,zero_mul,zero_mul]
      · exact mul_le_mul_of_nonneg_left (hcurv p he) ha
    have hpay2 : 2*a*length (holonomy (fun i => V (linkAt (blockPlaquetteTile p (1,1)) i)))≤2*a*ρ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpay (by norm_num : (0:ℝ)≤2)
    have hbound : length
        (holonomy (fun i => blockField U (linkAt p i))*(holonomy (fun i => blockField V (linkAt p i)))⁻¹)≤s+2*a*ρ :=
      h.trans (add_le_add (le_refl s) hpay2)
    have hn : 0≤length
      (holonomy (fun i => blockField U (linkAt p i))*(holonomy (fun i => blockField V (linkAt p i)))⁻¹) :=apply_nonneg length _
    have hsq:=(sq_le_sq₀ hn (add_nonneg hs
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) ha) hρ))).mpr hbound
    have hcs:=sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun j : Fin 2×Fin 2 => H (blockPlaquetteTile p j))
    norm_num only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at hcs
    change s^2≤4*(∑j : Fin 2×Fin 2,H (blockPlaquetteTile p j)^2) at hcs
    nlinarith [sq_nonneg (s-2*a*ρ)]
  calc
    _ ≤∑p : Plaquette 4 n,(8*(∑j : Fin 2×Fin 2,H (blockPlaquetteTile p j)^2)+
        8*ρ^2*D (blockPlaquetteBridge p)^2) :=sum_le_sum (fun p _ => hp p)
    _ =8*(∑p : Plaquette 4 n,∑j : Fin 2×Fin 2,H (blockPlaquetteTile p j)^2)+
        8*ρ^2*(∑p : Plaquette 4 n,D (blockPlaquetteBridge p)^2) :=by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
    _ ≤8*(∑p : Plaquette 4 (doubleIndex n),H p^2)+
        8*ρ^2*(16*∑l : Link 4 (doubleIndex n),D l^2) :=by
      gcongr
      · exact sum_blockPlaquetteTile_le (fun p => H p^2) (fun _ => sq_nonneg _)
      · exact sum_blockPlaquetteBridge_le (fun l => D l^2) (fun _ => sq_nonneg _)
    _ =_ :=by dsimp only [H,D];ring

/-- A two-level rooted fiber is uniformly coercive near a reference whose
relevant elementary curvature is small. All retained link values may be large. -/
theorem twice_rooted_pair_energy_le (n : ℕ)
    (U V : Link 4 (doubleIndex (doubleIndex n)) → SU2)
    (hU : ∀l,IsTree l → U l=1) (hV : ∀l,IsTree l → V l=1)
    (hBU : ∀l,IsTree l → blockField U l=1) (hBV : ∀l,IsTree l → blockField V l=1)
    (hB : blockField (blockField U)=blockField (blockField V))
    (hcurv : ∀p : Plaquette 4 (doubleIndex n),
      U (blockPlaquetteBridge p)≠V (blockPlaquetteBridge p) → length
      (holonomy (fun i => V (linkAt (blockPlaquetteTile p (1,1)) i)))≤1/6553600) :
    (∑l,length (U l*(V l)⁻¹)^2)≤2684367667200*∑p : Plaquette 4 (doubleIndex (doubleIndex n)),
      length (holonomy (fun i => U (linkAt p i))*(holonomy (fun i => V (linkAt p i)))⁻¹)^2 := by
  have h0:=rooted_pair_energy_le_with_block length length_conjugate U V hU hV
  have h1:=rooted_pair_energy_le length length_conjugate (blockField U) (blockField V) hBU hBV hB
  have hc:=rooted_block_pair_curvatureEnergy_le U V hU hV (by norm_num : (0:ℝ)≤1/6553600) hcurv
  norm_num only at hc
  linarith


open scoped Topology in
/-- The differential estimate retains the background-curvature requirement
only along paths whose bridge link varies. -/
theorem twice_rooted_tangent_energy_le (n : ℕ)
    (U : ℝ → Link 4 (doubleIndex (doubleIndex n)) → SU2)
    (A : Link 4 (doubleIndex (doubleIndex n)) → Matrix (Fin 2) (Fin 2) ℂ)
    (B : Plaquette 4 (doubleIndex (doubleIndex n)) → Matrix (Fin 2) (Fin 2) ℂ)
    (htree : ∀t l,IsTree l → U t l=1)
    (hcoarseTree : ∀t l,IsTree l → blockField (U t) l=1)
    (hblock : ∀t,blockField (blockField (U t))=blockField (blockField (U 0)))
    (hcurv : ∀t,∀p : Plaquette 4 (doubleIndex n),
      U t (blockPlaquetteBridge p)≠U 0 (blockPlaquetteBridge p) →
      length (holonomy (fun i => U 0 (linkAt (blockPlaquetteTile p (1,1)) i)))≤1/6553600)
    (hA : ∀l,HasDerivAt (fun t => (U t l).val) (A l) 0)
    (hB : ∀p,HasDerivAt (fun t => (holonomy (fun i => U t (linkAt p i))).val) (B p) 0) :
    (∑l,‖A l‖^2)≤2684367667200*∑p,‖B p‖^2 := by
  apply sum_sq_deriv_le_of_sum_sq_sub_le
    (fun l t => (U t l).val) (fun p t => (holonomy (fun i => U t (linkAt p i))).val)
    A B 2684367667200 hA hB
  intro t
  simpa only [length_mul_inv] using twice_rooted_pair_energy_le n (U t) (U 0)
    (htree t) (htree 0) (hcoarseTree t) (hcoarseTree 0) (hblock t) (hcurv t)

end TwoScaleComparison

/-- A cellwise reference lift of the retained coarse links. It records the
coarse contribution left by the ordered path comparison. -/
def referenceLift (c : Link 4 n → E) (l : Link 4 (doubleIndex n)) : E :=
  if parity l.1 l.2 = 1 then c (lowerSite l.1,l.2) else 1

@[simp] theorem referenceLift_mul (c d : Link 4 n → E) :
    referenceLift (c*d)=referenceLift c*referenceLift d := by
  funext l
  simp only [referenceLift,Pi.mul_apply]
  split_ifs <;> simp

@[simp] theorem referenceLift_one : referenceLift (1 : Link 4 n → E)=1 := by
  funext l
  simp [referenceLift]

@[simp] theorem referenceLift_inv (c : Link 4 n → E) :
    referenceLift c⁻¹=(referenceLift c)⁻¹ := by
  funext l
  simp only [referenceLift,Pi.inv_apply]
  split_ifs <;> simp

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

lemma sum_corner_one (μ : Fin 4) (a : ℝ) :
    (∑b : WilsonMaxwellBlock.Cell.Corner,if b μ=1 then a else 0)=8*a := by
  have hc : (Finset.univ.filter (fun b : WilsonMaxwellBlock.Cell.Corner => b μ=1)).card=8 := by
    fin_cases μ <;> decide
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const,hc,nsmul_eq_mul,Nat.cast_ofNat]

theorem sum_referenceLift (c : Link 4 n → E) (F : E → ℝ) (hF : F 1=0) :
    (∑l : Link 4 (doubleIndex n),F (referenceLift c l))=8*∑l : Link 4 n,F (c l) := by
  rw [Fintype.sum_prod_type,←Equiv.sum_comp (siteEquiv n)]
  simp only [Fintype.sum_prod_type,siteEquiv,Equiv.coe_fn_mk,
    referenceLift_embed,apply_ite,hF]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun μ _ => sum_corner_one μ _)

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

section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Finset MeasureTheory
open scoped Classical BigOperators

namespace Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge.Periodic
open WilsonDyadicGeometry
open WilsonBlockGauge
abbrev Site (L : ℕ) := Fin 4 → Fin L
abbrev Link (L : ℕ) := Site L × Fin 4

def next {L : ℕ} (x : Site L) (μ : Fin 4) : Site L :=
  Function.update x μ (CyclicCells.next (Nat.zero_lt_of_lt (x μ).isLt) (x μ))

abbrev Cell (L : ℕ) := Fin 4 → Fin (L/2)
abbrev Corner {L : ℕ} (c : Cell L) := ∀i,Fin (CyclicCells.width L (c i))

def embed {L : ℕ} (hL : 2≤L) (c : Cell L) (b : Corner c) : Site L :=
  CyclicCells.siteEquiv hL ⟨c,b⟩

def decompose {L : ℕ} (hL : 2≤L) (x : Site L) : Σc : Cell L,Corner c :=
  (CyclicCells.siteEquiv hL).symm x

@[simp] lemma decompose_embed {L : ℕ} (hL : 2≤L) (c : Cell L) (b : Corner c) :
    decompose hL (embed hL c b)=⟨c,b⟩ := (CyclicCells.siteEquiv hL).symm_apply_apply _

@[simp] lemma embed_decompose {L : ℕ} (hL : 2≤L) (x : Site L) :
    embed hL (decompose hL x).1 (decompose hL x).2=x := (CyclicCells.siteEquiv hL).apply_symm_apply _

lemma next_embed_internal {L : ℕ} (hL : 2≤L) (c : Cell L) (b : Corner c) (μ : Fin 4)
    (hb : (b μ).val+1<CyclicCells.width L (c μ)) :
    next (embed hL c b) μ=embed hL c (Function.update b μ ⟨(b μ).val+1,hb⟩) := by
  funext i
  by_cases hi : i=μ
  · subst i
    apply Fin.ext
    simp only [next,Function.update_self,CyclicCells.next_val,embed,CyclicCells.siteEquiv_apply]
    have hw:=CyclicCells.width_endpoint L (c μ)
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · apply Fin.ext
    simp only [next,Function.update_of_ne hi,embed,CyclicCells.siteEquiv_apply]

lemma next_embed_lower {L : ℕ} (hL : 2≤L) (c : Cell L) (b : Corner c) (μ : Fin 4)
    (hb : 0<(b μ).val) :
    next (embed hL c (BoxCell.lower b μ)) μ=embed hL c b := by
  have hstep : (BoxCell.lower b μ μ).val+1<CyclicCells.width L (c μ) := by
    simp only [BoxCell.lower,Function.update_self]
    have h:=(b μ).isLt
    omega
  rw [next_embed_internal hL c (BoxCell.lower b μ) μ hstep]
  congr 1
  funext i
  apply Fin.ext
  by_cases hi : i=μ
  · subst i
    simp only [Function.update_self,BoxCell.lower,Function.update_self]
    omega
  · simp only [Function.update_of_ne hi,BoxCell.lower,Function.update_of_ne hi]

/-- The last positive coordinate selects the parent in the increasing-coordinate tree. -/
def direction {w : Fin 4 → ℕ} (b : BoxCell.Corner w) : Fin 4 :=
  if h : (Finset.univ.filter (fun i => 0<(b i).val)).Nonempty then
    (Finset.univ.filter (fun i => 0<(b i).val)).max' h else 0

lemma positive_coordinates_nonempty {w : Fin 4 → ℕ} (b : BoxCell.Corner w)
    (hb : 0<BoxCell.weight b) : (Finset.univ.filter (fun i => 0<(b i).val)).Nonempty := by
  by_contra hn
  have hz (i : Fin 4) : (b i).val=0 := by
    by_contra hi
    exact hn ⟨i,by simp [Nat.pos_of_ne_zero hi]⟩
  simp only [BoxCell.weight,hz,Finset.sum_const_zero,lt_self_iff_false] at hb

lemma direction_eq_max {w : Fin 4 → ℕ} (b : BoxCell.Corner w)
    (hs : (Finset.univ.filter (fun i => 0<(b i).val)).Nonempty) :
    direction b=(Finset.univ.filter (fun i => 0<(b i).val)).max' hs := by
  rw [direction,dite_eq_left hs]

lemma direction_pos {w : Fin 4 → ℕ} (b : BoxCell.Corner w) (hb : 0<BoxCell.weight b) :
    0<(b (direction b)).val := by
  have hs:=positive_coordinates_nonempty b hb
  have he:=direction_eq_max b hs
  exact Eq.mpr (congrArg (fun i : Fin 4 => 0<(b i).val) he)
    (Finset.mem_filter.mp ((Finset.univ.filter (fun i => 0<(b i).val)).max'_mem hs)).2

lemma direction_highest {w : Fin 4 → ℕ} (b : BoxCell.Corner w) (hb : 0<BoxCell.weight b)
    (i : Fin 4) (hi : direction b < i) : (b i).val=0 := by
  unfold direction at hi
  split_ifs at hi with hs
  · by_contra hn
    have hm : i∈Finset.univ.filter (fun j => 0<(b j).val) := by simp [Nat.pos_of_ne_zero hn]
    exact (not_le_of_gt hi) ((Finset.univ.filter (fun j => 0<(b j).val)).le_max' i hm)
  · exact False.elim (hs (positive_coordinates_nonempty b hb))

lemma direction_eq {w : Fin 4 → ℕ} (b : BoxCell.Corner w) (μ : Fin 4)
    (hb : 0<(b μ).val) (hh : ∀i,μ < i → (b i).val=0) : direction b=μ := by
  have hsum : 0<BoxCell.weight b :=
    hb.trans_le (Finset.single_le_sum (f:=fun i => (b i).val) (fun i _ => Nat.zero_le _) (Finset.mem_univ μ))
  have hs:=positive_coordinates_nonempty b hsum
  have hlo : μ≤direction b := by
    rw [direction_eq_max b hs]
    exact (Finset.univ.filter (fun j => 0<(b j).val)).le_max' μ (by simp [hb])
  apply le_antisymm _ hlo
  by_contra hn
  have hz:=hh (direction b) (lt_of_not_ge hn)
  have hp:=direction_pos b hsum
  omega

def height {L : ℕ} (hL : 2≤L) (x : Site L) : ℕ := BoxCell.weight (decompose hL x).2

def parent {L : ℕ} (hL : 2≤L) (x : Site L) : Site L :=
  embed hL (decompose hL x).1 (BoxCell.lower (decompose hL x).2 (direction (decompose hL x).2))

def parentEdge {L : ℕ} (hL : 2≤L) (x : Site L) : Link L :=
  (parent hL x,direction (decompose hL x).2)

@[simp] lemma height_embed {L : ℕ} (hL : 2≤L) (c : Cell L) (b : Corner c) :
    height hL (embed hL c b)=BoxCell.weight b :=
  congrArg (fun z : Σa : Cell L,Corner a => BoxCell.weight z.2) (decompose_embed hL c b)

@[simp] lemma direction_decompose_embed {L : ℕ} (hL : 2≤L) (c : Cell L) (b : Corner c) :
    direction (decompose hL (embed hL c b)).2=direction b :=
  congrArg (fun z : Σa : Cell L,Corner a => direction z.2) (decompose_embed hL c b)

@[simp] lemma parent_embed {L : ℕ} (hL : 2≤L) (c : Cell L) (b : Corner c) :
    parent hL (embed hL c b)=embed hL c (BoxCell.lower b (direction b)) :=
  congrArg (fun z : Σa : Cell L,Corner a => embed hL z.1 (BoxCell.lower z.2 (direction z.2)))
    (decompose_embed hL c b)

lemma parent_height {L : ℕ} (hL : 2≤L) (x : Site L) (hx : 0<height hL x) :
    height hL x=height hL (parent hL x)+1 := by
  obtain ⟨⟨c,b⟩,rfl⟩:=(CyclicCells.siteEquiv hL).surjective x
  change 0<height hL (embed hL c b) at hx
  change height hL (embed hL c b)=height hL (parent hL (embed hL c b))+1
  simp only [height_embed,parent_embed] at hx ⊢
  exact (BoxCell.weight_lower b (direction b) (direction_pos b hx)).symm

lemma next_parentEdge {L : ℕ} (hL : 2≤L) (x : Site L) (hx : 0<height hL x) :
    next (parentEdge hL x).1 (parentEdge hL x).2=x := by
  obtain ⟨⟨c,b⟩,rfl⟩:=(CyclicCells.siteEquiv hL).surjective x
  change 0<height hL (embed hL c b) at hx
  change next (parentEdge hL (embed hL c b)).1 (parentEdge hL (embed hL c b)).2=embed hL c b
  simp only [height_embed] at hx
  simp only [parentEdge,parent_embed,direction_decompose_embed]
  exact next_embed_lower hL c b _ (direction_pos b hx)

/-- The exact cell forest on every finite periodic side, including odd sides. -/
def forest {L : ℕ} (hL : 2≤L) : WilsonBlockGauge.Forest (Site L) (Link L) where
  source:=Prod.fst
  target:=fun l => next l.1 l.2
  height:=height hL
  parent:=parent hL
  edge:=parentEdge hL
  parent_height:=parent_height hL
  source_edge:=fun _ _ => rfl
  target_edge:=next_parentEdge hL

lemma height_le_eight {L : ℕ} (hL : 2≤L) (x : Site L) : height hL x≤8 :=
  BoxCell.weight_le (fun i => (CyclicCells.width_bounds L ((decompose hL x).1 i)).2) _

lemma isTree_internal {L : ℕ} (hL : 2≤L) (c : Cell L) (b : Corner c) (μ : Fin 4)
    (hb : (b μ).val+1<CyclicCells.width L (c μ))
    (hh : ∀i,μ < i → (b i).val=0) : (forest hL).IsTree (embed hL c b,μ) := by
  let b' : Corner c := Function.update b μ ⟨(b μ).val+1,hb⟩
  have hpos : 0<(b' μ).val := by simp [b']
  have hhigh : ∀i,μ < i → (b' i).val=0 := by
    intro i hi
    simp only [b',Function.update_of_ne (ne_of_gt hi)]
    exact hh i hi
  have hdir : direction b'=μ := direction_eq b' μ hpos hhigh
  have hlower : BoxCell.lower b' μ=b := by
    funext i
    by_cases hi : i=μ
    · subst i
      apply Fin.ext
      simp [BoxCell.lower,b']
    · simp only [BoxCell.lower,Function.update_of_ne hi,b',Function.update_of_ne hi]
  refine ⟨embed hL c b',?_,?_⟩
  · change 0<height hL (embed hL c b')
    rw [height_embed]
    exact hpos.trans_le (Finset.single_le_sum (f:=fun i => (b' i).val) (fun i _ => Nat.zero_le _) (Finset.mem_univ μ))
  · change parentEdge hL (embed hL c b')=(embed hL c b,μ)
    simp only [parentEdge,parent_embed,direction_decompose_embed,hdir,hlower]

end Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge.Periodic


namespace Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge.Periodic
open WilsonDyadicGeometry
open WilsonBlockGauge

def localTree {L : ℕ} (z : Σc : Cell L,Corner c) (μ : Fin 4) : Prop :=
  (z.2 μ).val+1<CyclicCells.width L (z.1 μ) ∧ ∀i,μ < i → (z.2 i).val=0

@[simp] lemma localTree_decompose_embed {L : ℕ} (hL : 2≤L) (c : Cell L) (b : Corner c) (μ : Fin 4) :
    localTree (decompose hL (embed hL c b)) μ=localTree ⟨c,b⟩ μ :=
  congrArg (fun z => localTree z μ) (decompose_embed hL c b)

lemma isTree_iff_local {L : ℕ} (hL : 2≤L) (l : Link L) :
    (forest hL).IsTree l ↔ localTree (decompose hL l.1) l.2 := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨⟨c,b⟩,rfl⟩:=(CyclicCells.siteEquiv hL).surjective x
    change 0<height hL (embed hL c b) at hx
    rw [height_embed] at hx
    change localTree (decompose hL (parent hL (embed hL c b)))
      (direction (decompose hL (embed hL c b)).2)
    rw [parent_embed,direction_decompose_embed,localTree_decompose_embed]
    constructor
    · change (BoxCell.lower b (direction b) (direction b)).val+1<CyclicCells.width L (c (direction b))
      simp only [BoxCell.lower,Function.update_self]
      have hp:=direction_pos b hx
      have hlt:=(b (direction b)).isLt
      omega
    · intro i hi
      change (BoxCell.lower b (direction b) i).val=0
      simp only [BoxCell.lower,Function.update_of_ne (ne_of_gt hi)]
      exact direction_highest b hx i hi
  · rcases l with ⟨x,μ⟩
    obtain ⟨⟨c,b⟩,rfl⟩:=(CyclicCells.siteEquiv hL).surjective x
    intro h
    change localTree (decompose hL (embed hL c b)) μ at h
    rw [localTree_decompose_embed] at h
    exact isTree_internal hL c b μ h.1 h.2

def zeroCorner {L : ℕ} (c : Cell L) : Corner c :=
  fun i => ⟨0,by have h:=(CyclicCells.width_bounds L (c i)).1;omega⟩

def axisCorner {L : ℕ} (c : Cell L) (μ : Fin 4) : Corner c :=
  Function.update (zeroCorner c) μ
    ⟨CyclicCells.width L (c μ)-1,by have h:=(CyclicCells.width_bounds L (c μ)).1;omega⟩

def coarseLink {L : ℕ} (hL : 2≤L) (l : Link (L/2)) : Link L :=
  (embed hL l.1 (axisCorner l.1 l.2),l.2)

lemma coarseLink_injective {L : ℕ} (hL : 2≤L) : Function.Injective (coarseLink hL) := by
  rintro ⟨c,μ⟩ ⟨c',ν⟩ h
  have hμ : μ=ν:=congrArg Prod.snd h
  subst ν
  have he:=congrArg Prod.fst h
  change CyclicCells.siteEquiv hL ⟨c,axisCorner c μ⟩=CyclicCells.siteEquiv hL ⟨c',axisCorner c' μ⟩ at he
  have hc:=congrArg (fun z : Σa : Cell L,Corner a => z.1) ((CyclicCells.siteEquiv hL).injective he)
  change c=c' at hc
  subst c'
  rfl

lemma not_isTree_coarseLink {L : ℕ} (hL : 2≤L) (l : Link (L/2)) :
    ¬(forest hL).IsTree (coarseLink hL l) := by
  rw [isTree_iff_local]
  change ¬localTree (decompose hL (embed hL l.1 (axisCorner l.1 l.2))) l.2
  rw [localTree_decompose_embed]
  intro h
  have he:=h.1
  simp only [axisCorner,Function.update_self] at he
  have hw:=(CyclicCells.width_bounds L (l.1 l.2)).1
  omega

/-- An extended local cell coordinate, reduced only modulo the full fine side. -/
def point {L : ℕ} (hL : 2≤L) (c : Cell L) (v : Fin 4 → ℕ) : Site L :=
  fun i => ⟨(2*(c i).val+v i)%L,Nat.mod_lt _ (by omega)⟩

lemma point_corner {L : ℕ} (hL : 2≤L) (c : Cell L) (b : Corner c) :
    point hL c (BoxCell.point b)=embed hL c b := by
  funext i
  apply Fin.ext
  change (2*(c i).val+(b i).val)%L=2*(c i).val+(b i).val
  have hw:=CyclicCells.width_endpoint L (c i)
  have hb:=(b i).isLt
  exact Nat.mod_eq_of_lt (by omega)

lemma point_next {L : ℕ} (hL : 2≤L) (c : Cell L) (v : Fin 4 → ℕ) (μ : Fin 4) :
    point hL c (BoxCell.next v μ)=next (point hL c v) μ := by
  funext i
  apply Fin.ext
  by_cases hi : i=μ
  · subst i
    simp only [point,BoxCell.next,Function.update_self,next,CyclicCells.next_val]
    have h:=(Nat.add_mod (2*(c μ).val+v μ) 1 L)
    simpa only [Nat.mod_eq_of_lt (show 1<L by omega),Nat.add_assoc] using h
  · simp only [point,BoxCell.next,Function.update_of_ne hi,next,Function.update_of_ne hi]

/-- A closed-cell face at the endpoint belongs to the next rooted cell. -/
def closedCoordinate {L : ℕ} (hL : 2≤L) (c : Fin (L/2)) (t : ℕ) :
    Σa : Fin (L/2),Fin (CyclicCells.width L a) :=
  if h : t<CyclicCells.width L c then ⟨c,⟨t,h⟩⟩ else
    ⟨CyclicCells.next (by omega : 0<L/2) c,
      ⟨0,by have h:=(CyclicCells.width_bounds L (CyclicCells.next (by omega : 0<L/2) c)).1;omega⟩⟩

lemma closedCoordinate_of_lt {L : ℕ} (hL : 2≤L) (c : Fin (L/2)) {t : ℕ}
    (ht : t<CyclicCells.width L c) : closedCoordinate hL c t=⟨c,⟨t,ht⟩⟩ := by
  simp only [closedCoordinate,dite_eq_left ht]

lemma closedCoordinate_boundary_eq {L : ℕ} (hL : 2≤L) (c : Fin (L/2)) :
    closedCoordinate hL c (CyclicCells.width L c)=
      ⟨CyclicCells.next (by omega : 0<L/2) c,
        ⟨0,by have h:=(CyclicCells.width_bounds L (CyclicCells.next (by omega : 0<L/2) c)).1;omega⟩⟩ := by
  rw [closedCoordinate,dite_eq_right (lt_irrefl _)]

lemma closedCoordinate_boundary {L : ℕ} (hL : 2≤L) (c : Fin (L/2)) :
    (closedCoordinate hL c (CyclicCells.width L c)).2.val=0 :=
  congrArg (fun z : Σa : Fin (L/2),Fin (CyclicCells.width L a) => z.2.val)
    (closedCoordinate_boundary_eq hL c)

lemma closedCoordinate_endpoint {L : ℕ} (hL : 2≤L) (c : Fin (L/2)) (t : ℕ)
    (ht : t≤CyclicCells.width L c) :
    (CyclicCells.encode L (closedCoordinate hL c t)).val=(2*c.val+t)%L := by
  unfold closedCoordinate
  split_ifs with h
  · change 2*c.val+t=(2*c.val+t)%L
    have hw:=CyclicCells.width_endpoint L c
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · have he : t=CyclicCells.width L c:=by omega
    rw [he]
    change 2*((c.val+1)%(L/2))+0=(2*c.val+CyclicCells.width L c)%L
    have hc:=c.isLt
    by_cases hlast : c.val+1=L/2
    · simp only [CyclicCells.width,ite_eq_left hlast]
      have hleft : 2*c.val+(L-2*c.val)=L := by omega
      rw [hleft,hlast,Nat.mod_self,Nat.mod_self]
    · simp only [CyclicCells.width,ite_eq_right hlast]
      rw [Nat.mod_eq_of_lt (by omega : c.val+1<L/2),Nat.mod_eq_of_lt (by omega : 2*c.val+2<L)]
      omega

def closedDecompose {L : ℕ} (hL : 2≤L) (c : Cell L) (v : Fin 4 → ℕ) : Σa : Cell L,Corner a :=
  ⟨fun i => (closedCoordinate hL (c i) (v i)).1,fun i => (closedCoordinate hL (c i) (v i)).2⟩

lemma decompose_point {L : ℕ} (hL : 2≤L) (c : Cell L) (v : Fin 4 → ℕ)
    (hv : ∀i,v i≤CyclicCells.width L (c i)) :
    decompose hL (point hL c v)=closedDecompose hL c v := by
  apply (CyclicCells.siteEquiv hL).injective
  simp only [decompose,Equiv.apply_symm_apply]
  funext i
  apply Fin.ext
  exact (closedCoordinate_endpoint hL (c i) (v i) (hv i)).symm

lemma closedCoordinate_zero_val {L : ℕ} (hL : 2≤L) (c : Fin (L/2)) :
    (closedCoordinate hL c 0).2.val=0 := by
  have h : 0<CyclicCells.width L c := by have hw:=(CyclicCells.width_bounds L c).1;omega
  rw [closedCoordinate_of_lt hL c h]

lemma isTree_point {L : ℕ} (hL : 2≤L) (c : Cell L) (v : Fin 4 → ℕ)
    (hv : ∀i,v i≤CyclicCells.width L (c i)) (μ : Fin 4)
    (hμ : v μ+1<CyclicCells.width L (c μ) ∨ v μ=CyclicCells.width L (c μ))
    (hh : ∀i,μ < i → v i=0 ∨ v i=CyclicCells.width L (c i)) :
    (forest hL).IsTree (point hL c v,μ) := by
  rw [isTree_iff_local]
  change localTree (decompose hL (point hL c v)) μ
  rw [decompose_point hL c v hv]
  constructor
  · change (closedCoordinate hL (c μ) (v μ)).2.val+1<
      CyclicCells.width L (closedCoordinate hL (c μ) (v μ)).1
    rcases hμ with hμ | hμ
    · rw [closedCoordinate_of_lt hL (c μ) (by omega : v μ<CyclicCells.width L (c μ))]
      exact hμ
    · rw [hμ]
      apply Eq.mpr (congrArg (fun z : Σa : Fin (L/2),Fin (CyclicCells.width L a) =>
        z.2.val+1<CyclicCells.width L z.1) (closedCoordinate_boundary_eq hL (c μ)))
      change 0+1<CyclicCells.width L (CyclicCells.next (by omega : 0<L/2) (c μ))
      have hw:=(CyclicCells.width_bounds L (CyclicCells.next (by omega : 0<L/2) (c μ))).1
      omega
  · intro i hi
    change (closedCoordinate hL (c i) (v i)).2.val=0
    rcases hh i hi with h | h
    · rw [h,closedCoordinate_zero_val]
    · rw [h,closedCoordinate_boundary]

def cellField {L : ℕ} {E : Type*} (hL : 2≤L) (U : Link L → E) (c : Cell L) : BoxCell.Field E :=
  fun v μ => U (point hL c v,μ)

lemma cellField_rooted {L : ℕ} {E : Type*} [Group E] (hL : 2≤L) (U : Link L → E)
    (hU : ∀l,(forest hL).IsTree l → U l=1) (c : Cell L) :
    BoxCell.Rooted (fun i => CyclicCells.width L (c i)) (cellField hL U c) := by
  intro v μ hv hμ hh
  exact hU _ (isTree_point hL c v hv μ hμ hh)

lemma cellField_gaugeFix_rooted {L : ℕ} {E : Type*} [Group E] (hL : 2≤L)
    (U : Link L → E) (c : Cell L) :
    BoxCell.Rooted (fun i => CyclicCells.width L (c i)) (cellField hL ((forest hL).gaugeFix U) c) :=
  cellField_rooted hL _ ((forest hL).gaugeFix_tree U) c

end Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge.Periodic


namespace Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge.Periodic
open WilsonDyadicGeometry
open WilsonBlockGauge SU2WilsonBlockPilot SU2WilsonBlockIntegration
open MeasureTheory

lemma next_comm {L : ℕ} (x : Site L) (μ ν : Fin 4) : next (next x μ) ν=next (next x ν) μ := by
  by_cases h : μ=ν
  · subst ν
    rfl
  unfold next
  simp only [Function.update_of_ne h,Function.update_of_ne (Ne.symm h)]
  exact Function.update_comm h _ _ _

abbrev Orientation := {p : Fin 4 × Fin 4 // p.1 < p.2}
abbrev Plaquette (L : ℕ) := Site L × Orientation

def face {L : ℕ} {E : Type*} [Group E] (U : Link L → E) (x : Site L) (μ ν : Fin 4) : E :=
  U (x,μ) * U (next x μ,ν) * (U (next x ν,μ))⁻¹ * (U (x,ν))⁻¹

def gaugeAct {L : ℕ} {E : Type*} [Group E] (g : Site L → E) (U : Link L → E) (l : Link L) : E :=
  g l.1 * U l * (g (next l.1 l.2))⁻¹

lemma face_gaugeAct {L : ℕ} {E : Type*} [Group E] (g : Site L → E) (U : Link L → E)
    (x : Site L) (μ ν : Fin 4) :
    face (gaugeAct g U) x μ ν=g x * face U x μ ν * (g x)⁻¹ := by
  simp only [face,gaugeAct,next_comm x μ ν]
  group

lemma gaugeFix_eq_gaugeAct {L : ℕ} {E : Type*} [Group E] (hL : 2≤L) (U : Link L → E) :
    (forest hL).gaugeFix U=gaugeAct ((forest hL).gauge U) U := rfl

lemma cellField_face {L : ℕ} {E : Type*} [Group E] (hL : 2≤L) (U : Link L → E) (c : Cell L)
    (v : Fin 4 → ℕ) (μ ν : Fin 4) :
    BoxCell.face (cellField hL U c) v μ ν=face U (point hL c v) μ ν := by
  simp only [BoxCell.face,cellField,face,point_next]

end Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge.Periodic


namespace Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge.Periodic
open WilsonDyadicGeometry
open WilsonBlockGauge Finset

lemma sum_cell_corners {L : ℕ} (hL : 2≤L) (F : Site L → ℝ) :
    (∑c : Cell L,∑b : Corner c,F (embed hL c b))=∑x : Site L,F x := by
  simpa only [Fintype.sum_sigma,embed] using (CyclicCells.siteEquiv hL).sum_comp F

lemma point_axisEnd {L : ℕ} (hL : 2≤L) (c : Cell L) (μ : Fin 4) :
    point hL c (BoxCell.axisEnd (fun i => CyclicCells.width L (c i)) μ)=
      embed hL c (axisCorner c μ) := by
  have he : BoxCell.axisEnd (fun i => CyclicCells.width L (c i)) μ=BoxCell.point (axisCorner c μ) := by
    funext i
    by_cases hi : i=μ
    · subst i
      simp only [BoxCell.axisEnd,BoxCell.point,axisCorner,Function.update_self]
    · simp only [BoxCell.axisEnd,BoxCell.point,axisCorner,Function.update_of_ne hi,zeroCorner,Pi.zero_apply]
  rw [he,point_corner]

/-- Rooted fields with the same retained axis links have a local quadratic
comparison controlled by their ordered plaquette differences. -/
theorem rooted_pair_link_sq_le {L : ℕ} {E : Type*} [Group E] (hL : 2≤L)
    (δ : GroupSeminorm E) (hc : ∀g U,δ (g*U*g⁻¹)=δ U) (U V : Link L → E)
    (hU : ∀l,(forest hL).IsTree l → U l=1)
    (hV : ∀l,(forest hL).IsTree l → V l=1)
    (hB : ∀l : Link (L/2),U (coarseLink hL l)=V (coarseLink hL l))
    (c : Cell L) (b : Corner c) (μ : Fin 4) :
    δ (U (embed hL c b,μ)*(V (embed hL c b,μ))⁻¹)^2 ≤
      5184*∑a : Corner c,∑ν : Fin 4,∑ρ : Fin 4,
        δ (face U (embed hL c a) ν ρ*(face V (embed hL c a) ν ρ)⁻¹)^2 := by
  let W : Link L → E×E := fun l => (U l,V l)
  have hW : ∀l,(forest hL).IsTree l → W l=1 := by
    intro l hl
    exact Prod.ext (hU l hl) (hV l hl)
  have ha (ν : Fin 4) :
      pairDifference δ hc (cellField hL W c (BoxCell.axisEnd (fun i => CyclicCells.width L (c i)) ν) ν)=0 := by
    change δ (U (point hL c (BoxCell.axisEnd (fun i => CyclicCells.width L (c i)) ν),ν)*
      (V (point hL c (BoxCell.axisEnd (fun i => CyclicCells.width L (c i)) ν),ν))⁻¹)=0
    rw [point_axisEnd]
    change δ (U (coarseLink hL (c,ν))*(V (coarseLink hL (c,ν)))⁻¹)=0
    rw [hB,mul_inv_cancel,map_one_eq_zero]
  have hb:=BoxCell.rooted_sq_le (fun i => (CyclicCells.width_bounds L (c i)).2)
    (pairDifference δ hc) (cellField hL W c) (cellField_rooted hL W hW c) ha b μ
  have hδ (x : E×E) : pairDifference δ hc x=δ (x.1*x.2⁻¹) := rfl
  simpa only [cellField_face,point_corner,hδ,cellField,face,W,
    Prod.fst_mul,Prod.snd_mul,Prod.fst_inv,Prod.snd_inv] using hb

/-- Uniform comparison on every periodic volume, with no restriction on parity
or on the common retained holonomies. -/
theorem rooted_pair_energy_le {L : ℕ} {E : Type*} [Group E] (hL : 2≤L)
    (δ : GroupSeminorm E) (hc : ∀g U,δ (g*U*g⁻¹)=δ U) (U V : Link L → E)
    (hU : ∀l,(forest hL).IsTree l → U l=1)
    (hV : ∀l,(forest hL).IsTree l → V l=1)
    (hB : ∀l : Link (L/2),U (coarseLink hL l)=V (coarseLink hL l)) :
    (∑l : Link L,δ (U l*(V l)⁻¹)^2) ≤
      1679616*∑x : Site L,∑ν : Fin 4,∑ρ : Fin 4,δ (face U x ν ρ*(face V x ν ρ)⁻¹)^2 := by
  let Ecell (c : Cell L) : ℝ:=∑a : Corner c,∑ν : Fin 4,∑ρ : Fin 4,
    δ (face U (embed hL c a) ν ρ*(face V (embed hL c a) ν ρ)⁻¹)^2
  have hE (c : Cell L) : 0≤Ecell c := by dsimp [Ecell];positivity
  have hcell (c : Cell L) :
      (∑b : Corner c,∑μ : Fin 4,δ (U (embed hL c b,μ)*(V (embed hL c b,μ))⁻¹)^2)≤
        1679616*Ecell c := by
    calc
      _ ≤ ∑_b : Corner c,∑_μ : Fin 4,5184*Ecell c := by
        apply sum_le_sum
        intro b hb
        apply sum_le_sum
        intro μ hμ
        exact rooted_pair_link_sq_le hL δ hc U V hU hV hB c b μ
      _ = (Fintype.card (Corner c):ℝ)*4*(5184*Ecell c) := by simp;ring
      _ ≤ 81*4*(5184*Ecell c) := by
        have hcard : (Fintype.card (Corner c):ℝ)≤81 := by exact_mod_cast CyclicCells.local_cell_card_le L c
        gcongr
      _ = _ := by ring
  calc
    _ = ∑c : Cell L,∑b : Corner c,∑μ : Fin 4,δ (U (embed hL c b,μ)*(V (embed hL c b,μ))⁻¹)^2 := by
      rw [Fintype.sum_prod_type]
      exact (sum_cell_corners hL (fun x => ∑μ : Fin 4,δ (U (x,μ)*(V (x,μ))⁻¹)^2)).symm
    _ ≤ ∑c : Cell L,1679616*Ecell c := sum_le_sum (fun c _ => hcell c)
    _ = 1679616*∑c : Cell L,Ecell c := by rw [mul_sum]
    _ = _ := by
      congr 1
      exact sum_cell_corners hL (fun x => ∑ν : Fin 4,∑ρ : Fin 4,δ (face U x ν ρ*(face V x ν ρ)⁻¹)^2)

end Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge.Periodic


namespace Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge.Periodic
open WilsonDyadicGeometry
open WilsonBlockGauge Finset

lemma coordinate_decompose_next {L : ℕ} (hL : 2≤L) (c : Fin (L/2)) (b : Fin (CyclicCells.width L c)) :
    (CyclicCells.coordinateEquiv hL).symm
      (CyclicCells.next (by omega : 0<L) (CyclicCells.encode L ⟨c,b⟩))=
    if hb : b.val+1<CyclicCells.width L c then ⟨c,⟨b.val+1,hb⟩⟩ else
      ⟨CyclicCells.next (by omega : 0<L/2) c,
        ⟨0,by have h:=(CyclicCells.width_bounds L (CyclicCells.next (by omega : 0<L/2) c)).1;omega⟩⟩ := by
  apply (CyclicCells.coordinateEquiv hL).injective
  simp only [Equiv.apply_symm_apply]
  split_ifs with hb
  · exact CyclicCells.encode_next_internal hL c b hb
  · exact CyclicCells.encode_next_boundary hL c b (by have h:=b.isLt;omega)

def index {L : ℕ} (hL : 2≤L) (x : Site L) : Cell L := (decompose hL x).1

def terminal {L : ℕ} (hL : 2≤L) (x : Site L) (μ : Fin 4) : Prop :=
  ((decompose hL x).2 μ).val+1=CyclicCells.width L (index hL x μ)

@[simp] lemma index_embed {L : ℕ} (hL : 2≤L) (c : Cell L) (b : Corner c) :
    index hL (embed hL c b)=c := congrArg Sigma.fst (decompose_embed hL c b)

@[simp] lemma terminal_embed {L : ℕ} (hL : 2≤L) (c : Cell L) (b : Corner c) (μ : Fin 4) :
    terminal hL (embed hL c b) μ ↔ (b μ).val+1=CyclicCells.width L (c μ) := by
  exact Eq.to_iff (congrArg (fun z : Σa : Cell L,Corner a =>
    (z.2 μ).val+1=CyclicCells.width L (z.1 μ)) (decompose_embed hL c b))

lemma index_next {L : ℕ} (hL : 2≤L) (x : Site L) (μ : Fin 4) :
    index hL (next x μ)=if terminal hL x μ then next (index hL x) μ else index hL x := by
  obtain ⟨⟨c,b⟩,rfl⟩:=(CyclicCells.siteEquiv hL).surjective x
  change index hL (next (embed hL c b) μ)=if terminal hL (embed hL c b) μ then next (index hL (embed hL c b)) μ else index hL (embed hL c b)
  simp only [index_embed,terminal_embed]
  funext i
  by_cases hi : i=μ
  · subst i
    change ((CyclicCells.coordinateEquiv hL).symm (next (embed hL c b) μ μ)).1=_
    simp only [next,Function.update_self]
    change ((CyclicCells.coordinateEquiv hL).symm
      (CyclicCells.next (by omega : 0<L) (CyclicCells.encode L ⟨c μ,b μ⟩))).1=_
    rw [coordinate_decompose_next]
    by_cases hb : (b μ).val+1<CyclicCells.width L (c μ)
    · simp only [dite_eq_left hb,ite_eq_right (ne_of_lt hb)]
    · have he : (b μ).val+1=CyclicCells.width L (c μ) := by have h:=(b μ).isLt;omega
      simp only [dite_eq_right hb,ite_eq_left he,next,Function.update_self]
  · have he : index hL (next (embed hL c b) μ) i=c i := by
      change ((CyclicCells.coordinateEquiv hL).symm (next (embed hL c b) μ i)).1=c i
      rw [next,Function.update_of_ne hi]
      change ((CyclicCells.coordinateEquiv hL).symm ((CyclicCells.coordinateEquiv hL) ⟨c i,b i⟩)).1=c i
      rw [Equiv.symm_apply_apply]
    rw [he]
    split_ifs <;> simp only [next,Function.update_of_ne hi]

lemma terminal_next_of_ne {L : ℕ} (hL : 2≤L) (x : Site L) (μ ν : Fin 4) (h : ν≠μ) :
    terminal hL (next x μ) ν ↔ terminal hL x ν := by
  have he : next x μ ν=x ν := by simp only [next,Function.update_of_ne h]
  exact Eq.to_iff (congrArg (fun t : Fin L =>
    (((CyclicCells.coordinateEquiv hL).symm t).2).val+1=
      CyclicCells.width L ((CyclicCells.coordinateEquiv hL).symm t).1) he)

/-- A reference field carries the coarse ordered links on each terminal cell
face and is the identity on all internal coordinate steps. -/
def referenceLift {L : ℕ} {E : Type*} [Group E] (hL : 2≤L) (C : Link (L/2) → E) (l : Link L) : E :=
  if terminal hL l.1 l.2 then C (index hL l.1,l.2) else 1

lemma referenceLift_embed {L : ℕ} {E : Type*} [Group E] (hL : 2≤L) (C : Link (L/2) → E)
    (c : Cell L) (b : Corner c) (μ : Fin 4) :
    referenceLift hL C (embed hL c b,μ)=
      if (b μ).val+1=CyclicCells.width L (c μ) then C (c,μ) else 1 := by
  simp only [referenceLift,index_embed,terminal_embed]

lemma referenceLift_rooted {L : ℕ} {E : Type*} [Group E] (hL : 2≤L) (C : Link (L/2) → E)
    (l : Link L) (hl : (forest hL).IsTree l) : referenceLift hL C l=1 := by
  have hi:=(isTree_iff_local hL l).mp hl
  exact ite_eq_right (ne_of_lt hi.1)

lemma referenceLift_coarseLink {L : ℕ} {E : Type*} [Group E] (hL : 2≤L) (C : Link (L/2) → E)
    (l : Link (L/2)) : referenceLift hL C (coarseLink hL l)=C l := by
  rw [coarseLink,referenceLift_embed]
  have hw:=(CyclicCells.width_bounds L (l.1 l.2)).1
  simp only [axisCorner,Function.update_self,ite_eq_left (show CyclicCells.width L (l.1 l.2)-1+1=CyclicCells.width L (l.1 l.2) by omega)]

lemma face_referenceLift {L : ℕ} {E : Type*} [Group E] (hL : 2≤L) (C : Link (L/2) → E)
    (x : Site L) (μ ν : Fin 4) (hμν : μ≠ν) :
    face (referenceLift hL C) x μ ν=
      if terminal hL x μ ∧ terminal hL x ν then face C (index hL x) μ ν else 1 := by
  simp only [face,referenceLift,terminal_next_of_ne hL x μ ν hμν.symm,
    terminal_next_of_ne hL x ν μ hμν,index_next]
  by_cases hμ : terminal hL x μ <;> by_cases hν : terminal hL x ν <;>
    simp only [hμ,hν,ite_true,ite_false,true_and,false_and,and_true,and_false,inv_one,mul_one,one_mul,mul_inv_cancel]

end Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge.Periodic


namespace Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge.Periodic
open WilsonDyadicGeometry
open WilsonBlockGauge Finset

lemma path_eq_last {E : Type*} [Group E] (u : ℕ → E) (n : ℕ) (hu : ∀k,k<n → u k=1) :
    Rectangle.path u (n+1)=u n := by
  have hpath : Rectangle.path u n=1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Rectangle.path,ih (fun k hk => hu k (by omega)),hu n (by omega),mul_one]
  rw [Rectangle.path,hpath,one_mul]

lemma point_endpoint_shift {L : ℕ} (hL : 2≤L) (c : Cell L) (v : Fin 4 → ℕ) (μ : Fin 4) :
    point hL c (Function.update v μ (CyclicCells.width L (c μ)))=
      point hL (next c μ) (Function.update v μ 0) := by
  funext i
  apply Fin.ext
  by_cases hi : i=μ
  · subst i
    simp only [point,Function.update_self,next,Function.update_self]
    have he:=closedCoordinate_endpoint hL (c μ) (CyclicCells.width L (c μ)) le_rfl
    rw [closedCoordinate_boundary_eq] at he
    simpa only [CyclicCells.encode,CyclicCells.next_val,Nat.mod_mod] using
      congrArg (fun t : ℕ => t%L) he.symm
  · simp only [point,Function.update_of_ne hi,next,Function.update_of_ne hi]

lemma rooted_axis_path {L : ℕ} {E : Type*} [Group E] (hL : 2≤L) (U : Link L → E)
    (hU : ∀l,(forest hL).IsTree l → U l=1) (c : Cell L) (μ : Fin 4) :
    Rectangle.path (fun k => U (point hL c (Function.update 0 μ k),μ)) (CyclicCells.width L (c μ))=
      U (coarseLink hL (c,μ)) := by
  have hw:=(CyclicCells.width_bounds L (c μ)).1
  have he : CyclicCells.width L (c μ)=(CyclicCells.width L (c μ)-1)+1 := by omega
  conv_lhs => rw [he]
  rw [path_eq_last]
  · change U (point hL c (BoxCell.axisEnd (fun i => CyclicCells.width L (c i)) μ),μ)=_
    rw [point_axisEnd]
    rfl
  · intro k hk
    apply hU
    apply isTree_point
    · intro i
      by_cases hi : i=μ
      · subst i;simp only [Function.update_self];omega
      · simp only [Function.update_of_ne hi,Pi.zero_apply];omega
    · left;simp only [Function.update_self];omega
    · intro i hi
      left
      simp only [Function.update_of_ne (ne_of_gt hi),Pi.zero_apply]

def plane (μ ν : Fin 4) (i j : ℕ) : Fin 4 → ℕ := Function.update (Function.update 0 μ i) ν j

lemma plane_next_first (μ ν : Fin 4) (h : μ≠ν) (i j : ℕ) :
    BoxCell.next (plane μ ν i j) μ=plane μ ν (i+1) j := by
  unfold BoxCell.next plane
  simp only [Function.update_of_ne h,Function.update_self]
  rw [Function.update_comm h,Function.update_idem]
  exact Function.update_comm h.symm _ _ _

lemma plane_next_second (μ ν : Fin 4) (i j : ℕ) :
    BoxCell.next (plane μ ν i j) ν=plane μ ν i (j+1) := by
  simp only [BoxCell.next,plane,Function.update_self,Function.update_idem]

lemma rooted_rectangle_boundary {L : ℕ} {E : Type*} [Group E] (hL : 2≤L)
    (U : Link L → E) (hU : ∀l,(forest hL).IsTree l → U l=1)
    (c : Cell L) (μ ν : Fin 4) (hμν : μ≠ν) :
    Rectangle.boundary
      (fun i j => U (point hL c (plane μ ν i j),μ))
      (fun i j => U (point hL c (plane μ ν i j),ν))
      (CyclicCells.width L (c μ)) (CyclicCells.width L (c ν))=
        face (fun l => U (coarseLink hL l)) c μ ν := by
  have hzero (a : Fin 4) : Function.update (0 : Fin 4 → ℕ) a 0=0 := Function.update_eq_self a 0
  have hbottom (i : ℕ) : plane μ ν i 0=Function.update (0 : Fin 4 → ℕ) μ i := by
    unfold plane
    rw [Function.update_comm hμν,hzero]
  have hleft (j : ℕ) : plane μ ν 0 j=Function.update (0 : Fin 4 → ℕ) ν j := by
    unfold plane
    rw [hzero]
  have htop (i : ℕ) : point hL c (plane μ ν i (CyclicCells.width L (c ν)))=
      point hL (next c ν) (Function.update 0 μ i) := by
    rw [plane,point_endpoint_shift]
    change point hL (next c ν) (plane μ ν i 0)=_
    rw [hbottom]
  have hright (j : ℕ) : point hL c (plane μ ν (CyclicCells.width L (c μ)) j)=
      point hL (next c μ) (Function.update 0 ν j) := by
    rw [plane,Function.update_comm hμν,point_endpoint_shift]
    rw [Function.update_comm hμν.symm,hzero]
  have hwμ : CyclicCells.width L (next c ν μ)=CyclicCells.width L (c μ) := by simp only [next,Function.update_of_ne hμν]
  have hwν : CyclicCells.width L (next c μ ν)=CyclicCells.width L (c ν) := by simp only [next,Function.update_of_ne hμν.symm]
  simp only [Rectangle.boundary,hbottom,hleft,htop,hright]
  have hr:=rooted_axis_path hL U hU (next c μ) ν
  have ht:=rooted_axis_path hL U hU (next c ν) μ
  rw [hwν] at hr
  rw [hwμ] at ht
  rw [rooted_axis_path hL U hU c μ,hr,ht,rooted_axis_path hL U hU c ν]
  rfl

end Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge.Periodic


namespace Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge.Periodic
open WilsonDyadicGeometry
open WilsonBlockGauge SU2WilsonBlockPilot SU2WilsonBlockIntegration Finset

lemma face_self {L : ℕ} {E : Type*} [Group E] (U : Link L → E) (x : Site L) (μ : Fin 4) :
    face U x μ μ=1 := by unfold face;group

lemma face_swap {L : ℕ} {E : Type*} [Group E] (U : Link L → E) (x : Site L) (μ ν : Fin 4) :
    face U x ν μ=(face U x μ ν)⁻¹ := by unfold face;group

/-- The ordered sum includes both orientations; diagonal entries vanish. -/
def curvatureEnergy {L : ℕ} {E : Type*} [Group E] (δ : GroupSeminorm E) (U : Link L → E) : ℝ :=
  ∑x : Site L,∑μ : Fin 4,∑ν : Fin 4,δ (face U x μ ν)^2

lemma curvatureEnergy_nonneg {L : ℕ} {E : Type*} [Group E] (δ : GroupSeminorm E) (U : Link L → E) :
    0≤curvatureEnergy δ U := by unfold curvatureEnergy;positivity

lemma face_referenceLift_sq_le {L : ℕ} {E : Type*} [Group E] (hL : 2≤L)
    (δ : GroupSeminorm E) (C : Link (L/2) → E) (c : Cell L) (b : Corner c) (μ ν : Fin 4) :
    δ (face (referenceLift hL C) (embed hL c b) μ ν)^2≤δ (face C c μ ν)^2 := by
  by_cases h : μ=ν
  · subst ν;simp only [face_self,map_one_eq_zero,le_refl]
  · rw [face_referenceLift hL C _ μ ν h,index_embed]
    split_ifs
    · exact le_rfl
    · simpa only [map_one_eq_zero,zero_pow (by decide : 2≠0)] using sq_nonneg (δ (face C c μ ν))

/-- A conservative uniform reference-action comparison, sufficient for a
finite-volume partition recursion. -/
theorem curvatureEnergy_referenceLift_le {L : ℕ} {E : Type*} [Group E] (hL : 2≤L)
    (δ : GroupSeminorm E) (C : Link (L/2) → E) :
    curvatureEnergy δ (referenceLift hL C)≤81*curvatureEnergy δ C := by
  unfold curvatureEnergy
  rw [← sum_cell_corners hL (fun x => ∑μ : Fin 4,∑ν : Fin 4,δ (face (referenceLift hL C) x μ ν)^2)]
  calc
    _ ≤ ∑c : Cell L,(Fintype.card (Corner c):ℝ)*(∑μ : Fin 4,∑ν : Fin 4,δ (face C c μ ν)^2) := by
      apply sum_le_sum
      intro c hc
      calc
        _ ≤ ∑_b : Corner c,∑μ : Fin 4,∑ν : Fin 4,δ (face C c μ ν)^2 := by
          apply sum_le_sum;intro b hb
          apply sum_le_sum;intro μ hμ
          apply sum_le_sum;intro ν hν
          exact face_referenceLift_sq_le hL δ C c b μ ν
        _ = _ := by simp
    _ ≤ ∑c : Cell L,81*(∑μ : Fin 4,∑ν : Fin 4,δ (face C c μ ν)^2) := by
      apply sum_le_sum
      intro c hc
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast CyclicCells.local_cell_card_le L c
      · positivity
    _ = _ := by rw [mul_sum]

lemma rooted_coarse_face_sq_le {L : ℕ} {E : Type*} [Group E] (hL : 2≤L)
    (δ : GroupSeminorm E) (hc : ∀g U,δ (g*U*g⁻¹)=δ U)
    (U : Link L → E) (hU : ∀l,(forest hL).IsTree l → U l=1)
    (c : Cell L) (μ ν : Fin 4) (hμν : μ≠ν) :
    δ (face (fun l => U (coarseLink hL l)) c μ ν)^2≤
      9*∑i ∈ range (CyclicCells.width L (c μ)),∑j ∈ range (CyclicCells.width L (c ν)),
        δ (face U (point hL c (plane μ ν i j)) μ ν)^2 := by
  rw [←rooted_rectangle_boundary hL U hU c μ ν hμν]
  have h:=Rectangle.boundary_sq_le_nine δ hc
    (fun i j => U (point hL c (plane μ ν i j),μ))
    (fun i j => U (point hL c (plane μ ν i j),ν))
    (CyclicCells.width_bounds L (c μ)).2 (CyclicCells.width_bounds L (c ν)).2
  have hface (i j : ℕ) : Rectangle.face
      (fun i j => U (point hL c (plane μ ν i j),μ))
      (fun i j => U (point hL c (plane μ ν i j),ν)) i j=
        face U (point hL c (plane μ ν i j)) μ ν := by
    simp only [Rectangle.face,face,←point_next,plane_next_first μ ν hμν,plane_next_second]
  simpa only [hface] using h

end Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge.Periodic


namespace Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge.Periodic
open WilsonDyadicGeometry
open WilsonBlockGauge Finset

/-- The rectangular tile sits inside its unique half-open fine cell. -/
def planeCorner {L : ℕ} (c : Cell L) (μ ν : Fin 4) (hμν : μ≠ν)
    (i : Fin (CyclicCells.width L (c μ))) (j : Fin (CyclicCells.width L (c ν))) : Corner c :=
  fun k => ⟨plane μ ν i.val j.val k,by
    by_cases hkν : k=ν
    · subst k;simpa only [plane,Function.update_self] using j.isLt
    · by_cases hkμ : k=μ
      · subst k;simpa only [plane,Function.update_of_ne hμν,Function.update_self] using i.isLt
      · simp only [plane,Function.update_of_ne hkν,Function.update_of_ne hkμ,Pi.zero_apply]
        have h:=(CyclicCells.width_bounds L (c k)).1;omega⟩

lemma planeCorner_first {L : ℕ} (c : Cell L) (μ ν : Fin 4) (hμν : μ≠ν)
    (i : Fin (CyclicCells.width L (c μ))) (j : Fin (CyclicCells.width L (c ν))) :
    (planeCorner c μ ν hμν i j μ).val=i.val := by
  simp only [planeCorner,plane,Function.update_of_ne hμν,Function.update_self]

lemma planeCorner_second {L : ℕ} (c : Cell L) (μ ν : Fin 4) (hμν : μ≠ν)
    (i : Fin (CyclicCells.width L (c μ))) (j : Fin (CyclicCells.width L (c ν))) :
    (planeCorner c μ ν hμν i j ν).val=j.val := by
  simp only [planeCorner,plane,Function.update_self]

lemma point_plane_eq_embed {L : ℕ} (hL : 2≤L) (c : Cell L) (μ ν : Fin 4) (hμν : μ≠ν)
    (i : Fin (CyclicCells.width L (c μ))) (j : Fin (CyclicCells.width L (c ν))) :
    point hL c (plane μ ν i.val j.val)=embed hL c (planeCorner c μ ν hμν i j) :=
  point_corner hL c (planeCorner c μ ν hμν i j)

lemma tileSite_injective {L : ℕ} (hL : 2≤L) (μ ν : Fin 4) (hμν : μ≠ν) :
    Function.Injective (fun z : Σc : Cell L,Fin (CyclicCells.width L (c μ))×Fin (CyclicCells.width L (c ν)) =>
      embed hL z.1 (planeCorner z.1 μ ν hμν z.2.1 z.2.2)) := by
  rintro ⟨c,i,j⟩ ⟨c',i',j'⟩ he
  have hz:=(CyclicCells.siteEquiv hL).injective he
  have hc:=congrArg Sigma.fst hz
  change c=c' at hc
  subst c'
  have hb : planeCorner c μ ν hμν i j=planeCorner c μ ν hμν i' j' := eq_of_heq (Sigma.mk.inj hz).2
  have hi:=congrArg (fun b : Corner c => (b μ).val) hb
  have hj:=congrArg (fun b : Corner c => (b ν).val) hb
  simp only [planeCorner_first] at hi
  simp only [planeCorner_second] at hj
  have hie : i=i':=Fin.ext hi
  have hje : j=j':=Fin.ext hj
  subst i';subst j';rfl

lemma sum_tiles_le {L : ℕ} (hL : 2≤L) (μ ν : Fin 4) (hμν : μ≠ν)
    (F : Site L → ℝ) (hF : ∀x,0≤F x) :
    (∑c : Cell L,∑i ∈ range (CyclicCells.width L (c μ)),∑j ∈ range (CyclicCells.width L (c ν)),
      F (point hL c (plane μ ν i j)))≤∑x : Site L,F x := by
  let tile := fun z : Σc : Cell L,Fin (CyclicCells.width L (c μ))×Fin (CyclicCells.width L (c ν)) =>
    embed hL z.1 (planeCorner z.1 μ ν hμν z.2.1 z.2.2)
  have hs : (∑z,F (tile z))≤∑x : Site L,F x :=
    sum_le_sum_of_injOn tile (tileSite_injective hL μ ν hμν).injOn
      (subset_univ _) (fun _ _ => le_rfl) (fun x _ _ => hF x)
  simpa only [Fintype.sum_sigma,Fintype.sum_prod_type,tile,←point_plane_eq_embed,
    Finset.sum_range] using hs

/-- Coarse curvature is controlled by the fine action with a factor nine,
uniformly in volume and parity. Every fine tile is counted at most once
for each orientation. -/
theorem curvatureEnergy_coarse_le {L : ℕ} {E : Type*} [Group E] (hL : 2≤L)
    (δ : GroupSeminorm E) (hc : ∀g U,δ (g*U*g⁻¹)=δ U)
    (U : Link L → E) (hU : ∀l,(forest hL).IsTree l → U l=1) :
    curvatureEnergy δ (fun l => U (coarseLink hL l))≤9*curvatureEnergy δ U := by
  have horient (μ ν : Fin 4) :
      (∑c : Cell L,δ (face (fun l => U (coarseLink hL l)) c μ ν)^2)≤
        9*∑x : Site L,δ (face U x μ ν)^2 := by
    by_cases h : μ=ν
    · subst ν;simp only [face_self,map_one_eq_zero,zero_pow (by decide : 2≠0),sum_const_zero,mul_zero,le_refl]
    · calc
        _ ≤ ∑c : Cell L,9*∑i ∈ range (CyclicCells.width L (c μ)),∑j ∈ range (CyclicCells.width L (c ν)),
            δ (face U (point hL c (plane μ ν i j)) μ ν)^2 :=
          sum_le_sum (fun c _ => rooted_coarse_face_sq_le hL δ hc U hU c μ ν h)
        _ = 9*∑c : Cell L,∑i ∈ range (CyclicCells.width L (c μ)),∑j ∈ range (CyclicCells.width L (c ν)),
            δ (face U (point hL c (plane μ ν i j)) μ ν)^2 := by rw [mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (sum_tiles_le hL μ ν h (fun x => δ (face U x μ ν)^2) (fun _ => sq_nonneg _)) (by norm_num)
  unfold curvatureEnergy
  calc
    _ = ∑μ : Fin 4,∑ν : Fin 4,∑c : Cell L,δ (face (fun l => U (coarseLink hL l)) c μ ν)^2 := by
      rw [sum_comm]
      apply sum_congr rfl;intro μ hμ;rw [sum_comm]
    _ ≤ ∑μ : Fin 4,∑ν : Fin 4,9*∑x : Site L,δ (face U x μ ν)^2 := by
      apply sum_le_sum;intro μ hμ;apply sum_le_sum;intro ν hν;exact horient μ ν
    _ = _ := by
      simp only [←mul_sum]
      congr 1
      symm
      rw [sum_comm]
      apply sum_congr rfl;intro μ hμ;rw [sum_comm]

end Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge.Periodic


namespace Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge.Periodic
open WilsonDyadicGeometry
open WilsonBlockGauge Finset

lemma seminorm_difference_sq_le {E : Type*} [Group E] (δ : GroupSeminorm E) (a b : E) :
    δ (a*b⁻¹)^2≤2*δ a^2+2*δ b^2 := by
  have h:=map_mul_le_add δ a b⁻¹
  rw [map_inv_eq_map] at h
  have hs:=(sq_le_sq₀ (apply_nonneg δ _) (by positivity : 0≤δ a+δ b)).mpr h
  nlinarith [sq_nonneg (δ a-δ b)]

/-- A rooted field is controlled relative to its own retained holonomies by
fine curvature alone. No small-link or trivial-holonomy assumption is used. -/
theorem rooted_relative_energy_le {L : ℕ} {E : Type*} [Group E] (hL : 2≤L)
    (δ : GroupSeminorm E) (hc : ∀g U,δ (g*U*g⁻¹)=δ U)
    (U : Link L → E) (hU : ∀l,(forest hL).IsTree l → U l=1) :
    (∑l : Link L,δ (U l*(referenceLift hL (fun k => U (coarseLink hL k)) l)⁻¹)^2)≤
      2452239360*curvatureEnergy δ U := by
  let C : Link (L/2) → E:=fun k => U (coarseLink hL k)
  let V : Link L → E:=referenceLift hL C
  have hV : ∀l,(forest hL).IsTree l → V l=1 := referenceLift_rooted hL C
  have hB (l : Link (L/2)) : U (coarseLink hL l)=V (coarseLink hL l) :=
    (referenceLift_coarseLink hL C l).symm
  have hp:=rooted_pair_energy_le hL δ hc U V hU hV hB
  have hcurv : curvatureEnergy δ V≤729*curvatureEnergy δ U := by
    calc
      _ ≤ 81*curvatureEnergy δ C := curvatureEnergy_referenceLift_le hL δ C
      _ ≤ 81*(9*curvatureEnergy δ U) := mul_le_mul_of_nonneg_left (curvatureEnergy_coarse_le hL δ hc U hU) (by norm_num)
      _ = _ := by ring
  have hpair : (∑x : Site L,∑ν : Fin 4,∑ρ : Fin 4,δ (face U x ν ρ*(face V x ν ρ)⁻¹)^2)≤
      2*curvatureEnergy δ U+2*curvatureEnergy δ V := by
    calc
      _ ≤ ∑x : Site L,∑ν : Fin 4,∑ρ : Fin 4,(2*δ (face U x ν ρ)^2+2*δ (face V x ν ρ)^2) := by
        apply sum_le_sum;intro x hx
        apply sum_le_sum;intro ν hν
        apply sum_le_sum;intro ρ hρ
        exact seminorm_difference_sq_le δ _ _
      _ = _ := by simp only [curvatureEnergy,sum_add_distrib,←mul_sum]
  change (∑l : Link L,δ (U l*(V l)⁻¹)^2)≤_
  nlinarith

end Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge.Periodic


namespace Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge.Periodic
open WilsonDyadicGeometry
open WilsonBlockGauge SU2WilsonBlockPilot SU2WilsonBlockIntegration StrongCouplingTwist

lemma next_eq_step (n : ℕ) (x : StrongCouplingCrossing.Site 4 n) (μ : Fin 4) :
    next x μ=(x : StrongCouplingCrossing.Site 4 n)+StrongCouplingCrossing.step (n:=n) μ := by
  funext i
  by_cases hi : i=μ
  · subst i
    apply Fin.ext
    simp only [next,Function.update_self,CyclicCells.next_val]
    simp only [Pi.add_apply,StrongCouplingCrossing.step,ite_true]
    change ((x μ).val+1)%(n+3) = (x μ+1).val
    rw [ZMod.val_add,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (show 1<n+3 by omega)]
  · simp only [next,Function.update_of_ne hi,Pi.add_apply,StrongCouplingCrossing.step,hi,ite_false,add_zero]

lemma face_eq_holonomy (n : ℕ) (U : Link (n+3) → SU2) (p : Plaquette (n+3)) :
    face U p.1 p.2.val.1 p.2.val.2=
      holonomy (fun i => U (StrongCouplingCrossing.linkAt (n:=n) p i)) := by
  simp [face,holonomy,StrongCouplingCrossing.linkAt,next_eq_step]


end Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge.Periodic

end


noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
open MeasureTheory Finset
open scoped Classical BigOperators

namespace Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge.Periodic
open WilsonDyadicGeometry
lemma next_injective {L : ℕ} (μ : Fin 4) : Function.Injective (fun x : Site L => next x μ) := by
  intro x y h
  funext i
  by_cases hi : i=μ
  · subst i
    have he := congrArg (fun z : Site L => (z μ).val) h
    simp only [next,Function.update_self,CyclicCells.next_val] at he
    apply Fin.ext
    have hx := (x μ).isLt
    have hy := (y μ).isLt
    by_cases hxx : (x μ).val+1<L <;> by_cases hyy : (y μ).val+1<L
    · rw [Nat.mod_eq_of_lt hxx,Nat.mod_eq_of_lt hyy] at he;omega
    · have hh : (y μ).val+1=L := by omega
      rw [Nat.mod_eq_of_lt hxx,hh,Nat.mod_self] at he;omega
    · have hh : (x μ).val+1=L := by omega
      rw [hh,Nat.mod_self,Nat.mod_eq_of_lt hyy] at he;omega
    · omega
  · simpa only [next,Function.update_of_ne hi] using congrArg (fun z : Site L => z i) h

lemma sum_next {L : ℕ} (μ : Fin 4) (f : Site L → ℝ) :
    (∑x : Site L,f (next x μ))=∑x : Site L,f x :=
  Fintype.sum_bijective _ (Finite.injective_iff_bijective.mp (next_injective μ)) _ _ (fun _ => rfl)

lemma face_sq_le {L : ℕ} {E : Type*} [Group E] (δ : GroupSeminorm E)
    (U : Link L → E) (x : Site L) (μ ν : Fin 4) :
    δ (face U x μ ν)^2≤4*(δ (U (x,μ))^2+δ (U (next x μ,ν))^2+
      δ (U (next x ν,μ))^2+δ (U (x,ν))^2) := by
  simpa [StrongCouplingTwist.holonomy,face,Fin.sum_univ_four] using
    WilsonBlockGauge.seminorm_holonomy_sq_le δ ![U (x,μ),U (next x μ,ν),U (next x ν,μ),U (x,ν)]

lemma curvatureEnergy_le_linkEnergy {L : ℕ} {E : Type*} [Group E] (δ : GroupSeminorm E)
    (U : Link L → E) : curvatureEnergy δ U≤64*∑l : Link L,δ (U l)^2 := by
  have ho (μ ν : Fin 4) : (∑x : Site L,δ (face U x μ ν)^2)≤
      8*((∑x : Site L,δ (U (x,μ))^2)+(∑x : Site L,δ (U (x,ν))^2)) := by
    have h:=sum_le_sum (s:=univ) (fun x _ => face_sq_le δ U x μ ν)
    simp only [←mul_sum,sum_add_distrib] at h
    rw [sum_next μ (fun x => δ (U (x,ν))^2),sum_next ν (fun x => δ (U (x,μ))^2)] at h
    linarith
  calc
    _ = ∑μ : Fin 4,∑ν : Fin 4,∑x : Site L,δ (face U x μ ν)^2 := by
      unfold curvatureEnergy
      rw [sum_comm]
      congr 1
      funext μ
      exact sum_comm
    _ ≤ ∑μ : Fin 4,∑ν : Fin 4,8*((∑x : Site L,δ (U (x,μ))^2)+(∑x : Site L,δ (U (x,ν))^2)) := by
      gcongr with μ _ ν _
      exact ho μ ν
    _ = _ := by
      simp only [mul_add,sum_add_distrib,←mul_sum,sum_const,Fintype.card_fin,card_univ,nsmul_eq_mul,Nat.cast_ofNat,Fintype.sum_prod_type]
      rw [sum_comm (f:=fun x : Site L => fun μ : Fin 4 => δ (U (x,μ))^2)]
      ring

lemma pair_curvatureEnergy_le_linkEnergy {L : ℕ} {E : Type*} [Group E]
    (δ : GroupSeminorm E) (hc : ∀g U,δ (g*U*g⁻¹)=δ U) (U V : Link L → E) :
    (∑x : Site L,∑μ : Fin 4,∑ν : Fin 4,δ (face U x μ ν*(face V x μ ν)⁻¹)^2)≤
      64*∑l : Link L,δ (U l*(V l)⁻¹)^2 :=
  curvatureEnergy_le_linkEnergy (pairDifference δ hc) (fun l => (U l,V l))
end Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge.Periodic

end
