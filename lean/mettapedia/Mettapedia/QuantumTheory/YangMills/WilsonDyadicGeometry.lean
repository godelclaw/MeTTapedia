import Mettapedia.QuantumTheory.YangMills.StrongCouplingCrossing

/-!
# Nested separators and scale-two Wilson geometry

At mesh `s`, retain links lying in a coordinate face of the mesh: a transverse
coordinate is divisible by `s`. All other links are internal. Any internal
links in one plaquette have the same cell index. Thus distinct cells share
only retained links, and a plaquette cannot directly couple their interiors.

Scale-two blocking has a different target lattice: its side is half the
fine side, and a coarse link is the ordered product of two fine links.
After `j` changes the fine period and even-anchor distances are multiplied
by exactly `2^j`.
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace Mettapedia.QuantumTheory.YangMills.WilsonDyadicGeometry
open StrongCouplingCrossing
variable {d n : ℕ}

/-- A positive link is retained precisely when it lies in a transverse mesh
face; the full link, including both endpoints, then lies in that face. -/
def Retained (s : ℕ) (l : Link d n) : Prop :=
  ∃ i : Fin d, i ≠ l.2 ∧ s ∣ (l.1 i).val

/-- Index of the cell containing the origin, in ordinary integer coordinates. -/
def cell (s : ℕ) (x : Site d n) : Fin d → ℕ := fun i => (x i).val / s

theorem retained_of_dvd {s t : ℕ} (hst : s ∣ t) (l : Link d n)
    (h : Retained t l) : Retained s l := by
  obtain ⟨i, hi, hd⟩ := h
  exact ⟨i, hi, hst.trans hd⟩

theorem coarse_retained_fine (l : Link d n) (h : Retained 4 l) : Retained 2 l :=
  retained_of_dvd (by decide : 2 ∣ 4) l h

/-- An internal shifted link cannot have crossed a mesh face or the periodic
seam, since the shifted transverse coordinate would then be divisible by `s`. -/
theorem div_val_add_one {s : ℕ} (x : ZMod (n + 3))
    (h : ¬s ∣ (x + 1).val) : (x + 1).val / s = x.val / s := by
  have hval : (x + 1).val = (x.val + 1) % (n + 3) := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (by omega : 1 < n + 3)]
  have hx := x.val_lt
  have hlt : x.val + 1 < n + 3 := by
    by_contra hnot
    have heq : x.val + 1 = n + 3 := by omega
    rw [hval, heq, Nat.mod_self] at h
    exact h (dvd_zero _)
  rw [hval, Nat.mod_eq_of_lt hlt] at h ⊢
  exact Nat.succ_div_of_not_dvd h

theorem cell_step_eq {s : ℕ} (x : Site d n) (μ : Fin d)
    (h : ¬s ∣ (x μ + 1).val) : cell s (x + step μ) = cell s x := by
  funext i
  by_cases hi : i = μ
  · subst i
    simpa [cell, step] using div_val_add_one (n := n) (s := s) (x μ) h
  · simp [cell, step, hi]

/-- Every internal boundary link of a plaquette belongs to its base cell.
This is the geometric separation needed for exact conditional factorization. -/
theorem internal_link_cell (s : ℕ) (p : Plaquette d n) (i : Fin 4)
    (h : ¬Retained s (linkAt p i)) : cell s (linkAt p i).1 = cell s p.1 := by
  fin_cases i
  · rfl
  · apply cell_step_eq
    intro hd
    apply h
    refine ⟨p.2.1.1, ne_of_lt p.2.2, ?_⟩
    simpa [linkAt, step] using hd
  · apply cell_step_eq
    intro hd
    apply h
    refine ⟨p.2.1.2, ne_of_gt p.2.2, ?_⟩
    simpa [linkAt, step] using hd
  · rfl

/-- Distinct cell interiors never meet the same elementary plaquette. -/
theorem internal_support_same_cell (s : ℕ) (p : Plaquette d n)
    {l k : Link d n} (hl : l ∈ support p) (hk : k ∈ support p)
    (hil : ¬Retained s l) (hik : ¬Retained s k) : cell s l.1 = cell s k.1 := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hl
  obtain ⟨j, _, rfl⟩ := mem_image.mp hk
  exact (internal_link_cell s p i hil).trans (internal_link_cell s p j hik).symm

/-! ## Genuine scale-two links -/

/-- A coarse torus of side `n+3` is blocked from side `2(n+3)`. -/
abbrev doubleIndex (n : ℕ) := 2 * n + 3


/-- Checkerboard parity is well-defined on the even fine torus, including its seam. -/
def siteParity (x : Site d (doubleIndex n)) : ZMod 2 :=
  ∑μ,ZMod.castHom (show 2∣doubleIndex n+3 from ⟨n+3,by simp [doubleIndex];omega⟩) (ZMod 2) (x μ)

@[simp] lemma siteParity_add (x y : Site d (doubleIndex n)) :
    siteParity (x+y)=siteParity x+siteParity y := by
  simp [siteParity,Finset.sum_add_distrib]

@[simp] lemma siteParity_step (μ : Fin d) :
    siteParity (step μ : Site d (doubleIndex n))=1 := by
  simp [siteParity,step]

/-- Direction and parity give `2*d` colour classes of fine links. -/
def linkColour (l : Link d (doubleIndex n)) : Fin d × ZMod 2 := (l.2,siteParity l.1)

/-- A plaquette uses at most one link of each colour. -/
theorem linkColour_linkAt_injective (p : Plaquette d (doubleIndex n)) :
    Function.Injective (fun i => linkColour (linkAt p i)) := by
  intro i j h
  have hd := congrArg Prod.fst h
  have hp := congrArg Prod.snd h
  have hμν : p.2.1.1≠p.2.1.2 := ne_of_lt p.2.2
  have hνμ := hμν.symm
  fin_cases i <;> fin_cases j <;> simp_all [linkColour,linkAt]

/-- Different links of one colour cannot interact through an elementary plaquette. -/
theorem link_eq_of_colour_eq_of_mem_support (p : Plaquette d (doubleIndex n))
    {l k : Link d (doubleIndex n)} (hl : l∈support p) (hk : k∈support p)
    (h : linkColour l=linkColour k) : l=k := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hl
  obtain ⟨j,_,rfl⟩ := mem_image.mp hk
  exact congrArg (linkAt p) (linkColour_linkAt_injective p h)

theorem card_linkColours : Fintype.card (Fin d × ZMod 2)=2*d := by
  simp [Nat.mul_comm]

/-- Fine index for a prescribed finite number of genuine lattice rescalings. -/
def scaleIndex (n : ℕ) : ℕ → ℕ
  | 0 => n
  | j + 1 => doubleIndex (scaleIndex n j)

theorem scaleIndex_side (n j : ℕ) : scaleIndex n j + 3 = 2^j * (n+3) := by
  induction j with
  | zero => simp [scaleIndex]
  | succ j ih =>
    simp only [scaleIndex, doubleIndex, pow_succ]
    nlinarith


/-- Doubling a cyclic coordinate is an injective additive map into the
torus with twice the period. -/
def doubleCoordinate (n : ℕ) : ZMod (n + 3) →+ ZMod (doubleIndex n + 3) :=
  ZMod.lift (n + 3)
    ⟨AddMonoidHom.mk' (fun j : ℤ ↦ (2 : ZMod (doubleIndex n + 3)) * j)
      (by intro a b; simp [mul_add]), by
        change (2 : ZMod (doubleIndex n + 3)) * ((n + 3 : ℕ) : ZMod (doubleIndex n + 3)) = 0
        calc
          _ = ((doubleIndex n + 3 : ℕ) : ZMod (doubleIndex n + 3)) := by
            simp only [doubleIndex, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
            ring
          _ = 0 := ZMod.natCast_self _⟩

@[simp] theorem doubleCoordinate_intCast (n : ℕ) (j : ℤ) :
    doubleCoordinate n (j : ZMod (n + 3)) = (2 * j : ℤ) := by
  simp [doubleCoordinate]

theorem doubleCoordinate_apply (n : ℕ) (z : ZMod (n + 3)) :
    doubleCoordinate n z = ((2 * z.val : ℕ) : ZMod (doubleIndex n + 3)) := by
  simpa using doubleCoordinate_intCast n (z.val : ℤ)

@[simp] theorem val_doubleCoordinate (n : ℕ) (z : ZMod (n + 3)) :
    (doubleCoordinate n z).val = 2 * z.val := by
  rw [doubleCoordinate_apply, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by have h := z.val_lt; dsimp [doubleIndex]; omega)]

theorem doubleCoordinate_injective (n : ℕ) : Function.Injective (doubleCoordinate n) := by
  intro x y h
  have hv := congrArg ZMod.val h
  simp only [val_doubleCoordinate] at hv
  exact ZMod.val_injective (n + 3) (by omega)

/-- Coarse sites sit at the even sites of the fine lattice. -/
def doubleSite (x : Site d n) : Site d (doubleIndex n) := fun i ↦ doubleCoordinate n (x i)

@[simp] theorem doubleSite_add (x y : Site d n) :
    doubleSite (x + y) = doubleSite x + doubleSite y := by
  funext i
  exact map_add _ _ _

theorem doubleSite_injective : Function.Injective (doubleSite (d := d) (n := n)) := by
  intro x y h
  funext i
  exact doubleCoordinate_injective n (congrFun h i)

@[simp] theorem doubleSite_step (μ : Fin d) :
    doubleSite (step (n := n) μ) = step μ + step μ := by
  funext i
  by_cases h : i = μ
  · subst i
    simpa [doubleSite, step, one_add_one_eq_two] using doubleCoordinate_intCast n 1
  · simp [doubleSite, step, h]

/-- The two consecutive positively oriented fine links in a coarse link. -/
def blockEdge (l : Link d n) (b : Fin 2) : Link d (doubleIndex n) :=
  (doubleSite l.1 + b.val • step l.2, l.2)

@[simp] theorem blockEdge_zero (l : Link d n) :
    blockEdge l 0 = (doubleSite l.1, l.2) := by simp [blockEdge]

@[simp] theorem blockEdge_one (l : Link d n) :
    blockEdge l 1 = (doubleSite l.1 + step l.2, l.2) := by simp [blockEdge]

theorem blockEdge_endpoint (l : Link d n) :
    (blockEdge l 1).1 + step l.2 = doubleSite (l.1 + step l.2) := by
  simp [add_assoc]

theorem val_blockEdge_direction (l : Link d n) (b : Fin 2) :
    ((blockEdge l b).1 l.2).val = 2 * (l.1 l.2).val + b.val := by
  have he : (blockEdge l b).1 l.2 =
      ((2 * (l.1 l.2).val + b.val : ℕ) : ZMod (doubleIndex n + 3)) := by
    simp [blockEdge, doubleSite, step, doubleCoordinate_apply, nsmul_eq_mul]
  rw [he, ZMod.val_natCast]
  apply Nat.mod_eq_of_lt
  have hz := (l.1 l.2).val_lt
  have hb := b.isLt
  dsimp [doubleIndex]
  omega

/-- No fine edge is reused by two coarse paths, including across the
periodic seam. This supplies independent product-Haar block coordinates. -/
theorem blockEdge_injective : Function.Injective
    (fun p : Link d n × Fin 2 ↦ blockEdge p.1 p.2) := by
  rintro ⟨⟨x, μ⟩, b⟩ ⟨⟨y, ν⟩, c⟩ h
  have hdir : μ = ν := congrArg Prod.snd h
  subst ν
  have hv := congrArg (fun l : Link d (doubleIndex n) ↦ (l.1 μ).val) h
  change ((blockEdge (x, μ) b).1 μ).val = ((blockEdge (y, μ) c).1 μ).val at hv
  rw [val_blockEdge_direction, val_blockEdge_direction] at hv
  have hbc : b = c := Fin.ext (by have hb := b.isLt; have hc := c.isLt; omega)
  subst c
  have hx := congrArg Prod.fst h
  change doubleSite x + b.val • step μ = doubleSite y + b.val • step μ at hx
  have hxy := doubleSite_injective (add_right_cancel hx)
  subst y
  rfl

/-- The first and second halves as two disjoint copies of the coarse links. -/
def blockPair : Link d n ⊕ Link d n → Link d (doubleIndex n) :=
  Sum.elim (fun l ↦ blockEdge l 0) (fun l ↦ blockEdge l 1)

theorem blockPair_injective : Function.Injective (blockPair (d := d) (n := n)) := by
  intro a b h
  cases a with
  | inl l =>
    cases b with
    | inl k => exact congrArg Sum.inl (congrArg Prod.fst (@blockEdge_injective d n (l, 0) (k, 0) h))
    | inr k =>
      have hh : (0 : Fin 2) = 1 := congrArg Prod.snd (@blockEdge_injective d n (l, 0) (k, 1) h)
      exact (by decide : (0 : Fin 2) ≠ 1) hh |>.elim
  | inr l =>
    cases b with
    | inl k =>
      have hh : (1 : Fin 2) = 0 := congrArg Prod.snd (@blockEdge_injective d n (l, 1) (k, 0) h)
      exact (by decide : (1 : Fin 2) ≠ 0) hh |>.elim
    | inr k => exact congrArg Sum.inr (congrArg Prod.fst (@blockEdge_injective d n (l, 1) (k, 1) h))

/-- Fine links that occur in no coarse two-link path remain fluctuation
coordinates; they are integrated rather than deleted. -/
abbrev UnusedLink (d n : ℕ) :=
  {l : Link d (doubleIndex n) // l ∉ Set.range (blockPair (d := d) (n := n))}

/-- Every fine link is uniquely a first half, a second half, or an unused
edge. This finite equivalence is the index map of the Haar block chart. -/
def blockIndexEquiv (d n : ℕ) :
    ((Link d n ⊕ Link d n) ⊕ UnusedLink d n) ≃ Link d (doubleIndex n) :=
  ((Equiv.ofInjective (blockPair (d := d) (n := n)) blockPair_injective).sumCongr
    (Equiv.refl (UnusedLink d n))).trans
    (@Equiv.Set.sumCompl _ (Set.range blockPair) (Classical.decPred _))

@[simp] theorem blockIndexEquiv_first (l : Link d n) :
    blockIndexEquiv d n (.inl (.inl l)) = blockEdge l 0 := rfl

@[simp] theorem blockIndexEquiv_second (l : Link d n) :
    blockIndexEquiv d n (.inl (.inr l)) = blockEdge l 1 := rfl

@[simp] theorem blockIndexEquiv_unused (l : UnusedLink d n) :
    blockIndexEquiv d n (.inr l) = l.val := rfl

/-- Circle distances scale exactly with the lattice spacing and period. -/
theorem norm_doubleCoordinate (z : ZMod (n + 3)) :
    ‖coordinateCircle (doubleIndex n) (doubleCoordinate n z)‖ =
      2 * ‖coordinateCircle n z‖ := by
  have hp : (doubleIndex n : ℝ) + 3 = 2 * ((n : ℝ) + 3) := by
    simp only [doubleIndex, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [coordinateCircle_apply, val_doubleCoordinate, coordinateCircle_apply, hp]
  simpa only [Nat.cast_mul, Nat.cast_ofNat, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    using AddCircle.norm_coe_mul (n + 3 : ℝ) (z.val : ℝ) 2

/-- The original sup-circle metric becomes twice the coarse metric on
even base points. Link directions retain their zero-distance multiplicity. -/
theorem dist_blockEdge_zero (l k : Link d n) :
    dist (blockEdge l 0) (blockEdge k 0) = 2 * dist l k := by
  have hc (i : Fin d) :
      dist (position (blockEdge l 0) i) (position (blockEdge k 0) i) =
        2 * dist (position l i) (position k i) := by
    simpa only [position, blockEdge_zero, doubleSite, dist_eq_norm, ← map_sub]
      using norm_doubleCoordinate (l.1 i - k.1 i)
  rw [dist_link_eq, dist_link_eq]
  apply le_antisymm
  · apply (dist_pi_le_iff (by positivity : 0 ≤ 2 * dist (position l) (position k))).mpr
    intro i
    rw [hc]
    exact mul_le_mul_of_nonneg_left (dist_le_pi_dist (position l) (position k) i) (by norm_num)
  · have h : dist (position l) (position k) ≤
        dist (position (blockEdge l 0)) (position (blockEdge k 0)) / 2 := by
      apply (dist_pi_le_iff (by positivity)).mpr
      intro i
      have hi := dist_le_pi_dist (position (blockEdge l 0)) (position (blockEdge k 0)) i
      rw [hc] at hi
      linarith
    linarith

/-- Noncommutative link multiplication keeps path order. -/
def blockField {E : Type*} [Mul E] (U : Link d (doubleIndex n) → E) : Link d n → E :=
  fun l ↦ U (blockEdge l 0) * U (blockEdge l 1)

/-- The lattice gauge action at the initial and final vertices of a link. -/
def gaugeAct {E : Type*} [Group E] (g : Site d n → E) (U : Link d n → E) : Link d n → E :=
  fun l ↦ g l.1 * U l * (g (l.1 + step l.2))⁻¹

/-- Gauge factors at the intermediate fine vertex cancel without commuting
any group elements. The retained gauge is restriction to the even sites. -/
theorem blockField_gaugeAct {E : Type*} [Group E]
    (g : Site d (doubleIndex n) → E) (U : Link d (doubleIndex n) → E) :
    blockField (gaugeAct g U) = gaugeAct (fun x ↦ g (doubleSite x)) (blockField U) := by
  funext l
  simp only [blockField, gaugeAct, blockEdge_zero, blockEdge_one]
  rw [← blockEdge_endpoint l]
  simp only [blockEdge_one]
  group

/-- Gauge factors telescope around the plaquette in its original noncommutative order. -/
theorem holonomy_gaugeAct {E : Type*} [Group E]
    (g : Site d n → E) (U : Link d n → E) (p : Plaquette d n) :
    holonomy (fun i ↦ gaugeAct g U (linkAt p i)) =
      g p.1 * holonomy (fun i ↦ U (linkAt p i)) * (g p.1)⁻¹ := by
  dsimp [holonomy, linkAt, gaugeAct]
  rw [show p.1 + step p.2.1.1 + step p.2.1.2 =
    p.1 + step p.2.1.2 + step p.2.1.1 by abel]
  group

/-- The lifted rotation sites lie within one fine step of their even anchors. -/
theorem dist_blockEdge_halves_le (l : Link d n) : dist (blockEdge l 0) (blockEdge l 1) ≤ 1 := by
  rw [dist_link_eq]
  apply (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  apply dist_coordinateCircle_le_one (x := doubleSite l.1 i)
  · simp [blockEdge_zero]
  · by_cases hi : i = l.2
    · simp [blockEdge_one, step, hi]
    · simp [blockEdge_one, step, hi]

theorem dist_coarse_le_second (l k : Link d n) :
    2 * dist l k ≤ dist (blockEdge l 1) (blockEdge k 1) + 2 := by
  have h := dist_triangle4 (blockEdge l 0) (blockEdge l 1) (blockEdge k 1) (blockEdge k 0)
  rw [dist_blockEdge_zero, dist_comm (blockEdge k 1)] at h
  have hl := dist_blockEdge_halves_le l
  have hk := dist_blockEdge_halves_le k
  linarith


/-- No elementary plaquette contains both consecutive halves of a coarse
link. Parallel sides differ only in a transverse coordinate. -/
theorem no_blockPair_in_support (p : Plaquette d (doubleIndex n)) (l : Link d n) :
    ¬(blockEdge l 0 ∈ support p ∧ blockEdge l 1 ∈ support p) := by
  rintro ⟨h0, h1⟩
  have he0 := support_parallel_coordinate p (blockEdge l 0) h0
  have he1 := support_parallel_coordinate p (blockEdge l 1) h1
  have hd0 : (blockEdge l 0).2 = l.2 := rfl
  have hd1 : (blockEdge l 1).2 = l.2 := rfl
  rw [hd0] at he0
  rw [hd1] at he1
  have he := congrArg ZMod.val (he0.trans he1.symm)
  rw [val_blockEdge_direction, val_blockEdge_direction] at he
  norm_num at he

/-- The even-anchor embedding after a prescribed number of scale changes. -/
def scaleAnchor : (j : ℕ) → Link d n → Link d (scaleIndex n j)
  | 0, l => l
  | j + 1, l => blockEdge (scaleAnchor j l) 0

theorem dist_scaleAnchor (j : ℕ) (l k : Link d n) :
    dist (scaleAnchor j l) (scaleAnchor j k) = (2 : ℝ)^j * dist l k := by
  induction j with
  | zero =>
    change dist l k = (2 : ℝ)^0 * dist l k
    rw [pow_zero, one_mul]
  | succ j ih =>
    change dist (blockEdge (scaleAnchor j l) 0) (blockEdge (scaleAnchor j k) 0) = _
    rw [dist_blockEdge_zero, ih, pow_succ]
    ring


/-- The additive coordinate embedding after finitely many actual scale changes. -/
def scaleCoordinate (n : ℕ) : (j : ℕ) → ZMod (n+3) →+ ZMod (scaleIndex n j+3)
  | 0 => AddMonoidHom.id _
  | j+1 => (doubleCoordinate (scaleIndex n j)).comp (scaleCoordinate n j)

@[simp] theorem val_scaleCoordinate (n j : ℕ) (x : ZMod (n+3)) :
    (scaleCoordinate n j x).val = 2^j*x.val := by
  induction j with
  | zero =>
    change x.val=1*x.val
    exact (one_mul _).symm
  | succ j ih =>
    change (doubleCoordinate _ (scaleCoordinate n j x)).val = _
    rw [val_doubleCoordinate, ih, pow_succ]
    ring

/-- The simultaneous coordinate embedding, including periodic seams. -/
def scaleSite (n j : ℕ) (x : Site d n) : Site d (scaleIndex n j) :=
  fun μ => scaleCoordinate n j (x μ)

@[simp] theorem scaleSite_zero (x : Site d n) : scaleSite n 0 x = x := rfl

@[simp] theorem scaleSite_succ (j : ℕ) (x : Site d n) :
    scaleSite n (j+1) x = doubleSite (scaleSite n j x) := rfl

theorem scaleCoordinate_injective (n j : ℕ) : Function.Injective (scaleCoordinate n j) := by
  intro x y h
  apply ZMod.val_injective (n+3)
  have hv := congrArg ZMod.val h
  simp only [val_scaleCoordinate] at hv
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^j) hv

theorem scaleSite_injective (d n j : ℕ) : Function.Injective (scaleSite (d:=d) n j) := by
  intro x y h
  funext μ
  exact scaleCoordinate_injective n j (congrFun h μ)

/-- Extend a coarse field by zero away from the embedded coarse sites. -/
def sparseScale {V : Type*} [Zero V] {d n : ℕ} (j : ℕ) (f : Site d n → V) :
    Site d (scaleIndex n j) → V := Function.extend (scaleSite n j) f 0

@[simp] theorem sparseScale_anchor {V : Type*} [Zero V] {d n : ℕ} (j : ℕ)
    (f : Site d n → V) (x : Site d n) : sparseScale j f (scaleSite n j x)=f x :=
  (scaleSite_injective d n j).extend_apply f 0 x

@[simp] theorem sparseScale_off {V : Type*} [Zero V] {d n : ℕ} (j : ℕ)
    (f : Site d n → V) (x : Site d (scaleIndex n j)) (hx : x∉Set.range (scaleSite (d:=d) n j)) :
    sparseScale j f x=0 := Function.extend_apply' f (fun _ : Site d (scaleIndex n j) => (0:V)) x hx

theorem sum_sparseScale_sq {d n : ℕ} (j : ℕ) (f : Site d n → ℝ) :
    ∑ x,sparseScale j f x^2 = ∑ x,f x^2 := by
  symm
  apply Fintype.sum_of_injective (scaleSite n j) (scaleSite_injective d n j)
  · intro x hx
    rw [sparseScale_off j f x hx, zero_pow (by decide : 2≠0)]
  · intro x
    rw [sparseScale_anchor]

theorem scaleAnchor_eq_scaleSite (j : ℕ) (l : Link d n) :
    scaleAnchor j l = (scaleSite n j l.1, l.2) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change blockEdge (scaleAnchor j l) 0 = _
    rw [ih]
    exact (blockEdge_zero _).trans rfl

/-- Successive ordered link products; no regrouping or commutation is imposed. -/
def iteratedBlock {E : Type*} [Mul E] (n : ℕ) :
    (j : ℕ) → (Link d (scaleIndex n j) → E) → Link d n → E
  | 0, U => U
  | j+1, U => iteratedBlock n j (blockField U)

@[simp] theorem iteratedBlock_one {E : Type*} [MulOneClass E] (n j : ℕ) :
    iteratedBlock (d:=d) (E:=E) n j 1 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : blockField (1 : Link d (doubleIndex (scaleIndex n j)) → E) = 1 := by
      funext l
      exact one_mul 1
    change iteratedBlock n j (blockField 1)=1
    exact (congrArg (iteratedBlock (d:=d) n j) h).trans ih

/-- All intermediate gauge factors cancel; only the embedded coarse vertices remain. -/
theorem iteratedBlock_gaugeAct {E : Type*} [Group E] (n : ℕ) : ∀ j
    (g : Site d (scaleIndex n j) → E) (U : Link d (scaleIndex n j) → E),
    iteratedBlock n j (gaugeAct g U) = gaugeAct (fun x => g (scaleSite n j x)) (iteratedBlock n j U) := by
  intro j
  induction j with
  | zero => intro g U; rfl
  | succ j ih =>
    intro g U
    dsimp only [scaleIndex] at g U ⊢
    change iteratedBlock n j (blockField (gaugeAct g U)) = _
    rw [blockField_gaugeAct, ih]
    rfl

/-- Drop the direction-zero coordinate. -/
def transverseSite (x : Site (d+1) n) : Site d n := fun μ => x μ.succ

@[simp] theorem transverseSite_doubleSite (x : Site (d+1) n) :
    transverseSite (doubleSite x) = doubleSite (transverseSite x) := rfl

@[simp] theorem transverseSite_scaleSite (j : ℕ) (x : Site (d+1) n) :
    transverseSite (scaleSite n j x) = scaleSite n j (transverseSite x) := rfl

@[simp] theorem transverseSite_add_step_zero (x : Site (d+1) n) :
    transverseSite (x+step 0) = transverseSite x := by
  funext μ
  simp [transverseSite, step, Fin.succ_ne_zero]

/-- A connection supported in direction zero, constant along that direction. -/
def axialConnection {E : Type*} [One E] (f : Site d n → E) : Link (d+1) n → E :=
  fun l => if l.2 = 0 then f (transverseSite l.1) else 1

theorem blockField_axialConnection {E : Type*} [MulOneClass E]
    (f : Site d (doubleIndex n) → E) :
    blockField (axialConnection f) = axialConnection (fun x => f (doubleSite x)*f (doubleSite x)) := by
  funext l
  by_cases h : l.2=0
  · simp [blockField, axialConnection, blockEdge_zero, blockEdge_one, h]
  · simp [blockField, axialConnection, blockEdge_zero, blockEdge_one, h]

/-- On an axial connection, the composite block samples one transverse site
and raises its link to the ordered-path length. -/
theorem iteratedBlock_axialConnection {E : Type*} [Monoid E] (n : ℕ) : ∀ j
    (f : Site d (scaleIndex n j) → E),
    iteratedBlock n j (axialConnection f) = axialConnection (fun x => f (scaleSite n j x)^(2^j)) := by
  intro j
  induction j with
  | zero =>
    intro f
    dsimp only [scaleIndex] at f ⊢
    simp only [iteratedBlock, scaleSite_zero, pow_zero, pow_one]
  | succ j ih =>
    intro f
    dsimp only [scaleIndex] at f ⊢
    change iteratedBlock n j (blockField (axialConnection f)) = _
    calc
      _ = iteratedBlock n j (axialConnection (fun x => f (doubleSite x)*f (doubleSite x))) :=
        congrArg (iteratedBlock n j) (blockField_axialConnection f)
      _ = axialConnection (fun x => (f (doubleSite (scaleSite n j x))*f (doubleSite (scaleSite n j x)))^(2^j)) := ih _
      _ = _ := by
        congr 1
        funext x
        rw [← pow_two, ← pow_mul]
        change _ = f (doubleSite (scaleSite n j x))^(2^(j+1))
        congr 1
        rw [pow_succ]
        omega



#print axioms coarse_retained_fine
#print axioms internal_link_cell
#print axioms internal_support_same_cell
end Mettapedia.QuantumTheory.YangMills.WilsonDyadicGeometry

/-! ## Nonexpanding projection to coarse cells -/

namespace Mettapedia.QuantumTheory.YangMills.WilsonDyadicGeometry
open StrongCouplingCrossing
/-- Round a fine cyclic coordinate down to its scale-two cell. -/
def halfCoordinate (n : ℕ) (z : ZMod (doubleIndex n + 3)) : ZMod (n+3) := ((z.val / 2 : ℕ) : ZMod (n+3))

@[simp] theorem val_halfCoordinate (n : ℕ) (z : ZMod (doubleIndex n+3)) :
    (halfCoordinate n z).val = z.val / 2 := by
  rw [halfCoordinate, ZMod.val_natCast, Nat.mod_eq_of_lt]
  have hz := z.val_lt
  dsimp [doubleIndex] at hz
  omega

/-- Crossing the odd fine coordinate advances the coarse cell, including the periodic seam. -/
lemma halfCoordinate_add_one (n : ℕ) (z : ZMod (doubleIndex n+3)) :
    halfCoordinate n (z+1)=halfCoordinate n z+(if z.val%2=1 then 1 else 0) := by
  have hL : doubleIndex n+3=2*(n+3) := by unfold doubleIndex;omega
  have hv : z.val<2*(n+3) := by simpa only [hL] using z.val_lt
  have hval : (z+1).val=(z.val+1)%(2*(n+3)) := by
    rw [ZMod.val_add,ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (by unfold doubleIndex;omega : 1<doubleIndex n+3)]
    exact congrArg (fun m : ℕ => (z.val+1)%m) hL
  unfold halfCoordinate
  rw [hval]
  by_cases hw : z.val+1<2*(n+3)
  · rw [Nat.mod_eq_of_lt hw]
    by_cases ho : z.val%2=1
    · rw [ite_eq_left ho,show (z.val+1)/2=z.val/2+1 by omega,Nat.cast_add,Nat.cast_one]
    · rw [ite_eq_right ho,show (z.val+1)/2=z.val/2 by omega,add_zero]
  · have he : z.val+1=2*(n+3) := by omega
    have ho : z.val%2=1 := by omega
    have hd : z.val/2+1=n+3 := by omega
    rw [he,Nat.mod_self,Nat.zero_div,Nat.cast_zero,ite_eq_left ho,←Nat.cast_one,←Nat.cast_add,hd,ZMod.natCast_self]

theorem dist_halfCoordinate_le_of_le (n : ℕ) (a b : ZMod (doubleIndex n+3))
    (hba : b.val ≤ a.val) :
    dist (coordinateCircle n (halfCoordinate n a)) (coordinateCircle n (halfCoordinate n b)) ≤
      dist (coordinateCircle (doubleIndex n) a) (coordinateCircle (doubleIndex n) b) := by
  have hab : (halfCoordinate n b).val ≤ (halfCoordinate n a).val := by
    simp only [val_halfCoordinate]
    exact Nat.div_le_div_right hba
  simp only [dist_eq_norm, ← map_sub, norm_coordinateCircle_eq,
    ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub hab, ZMod.val_sub hba, val_halfCoordinate]
  apply Nat.cast_le.mpr
  apply min_le_min
  · omega
  · have ha := a.val_lt
    have hb := b.val_lt
    dsimp [doubleIndex] at *
    omega

theorem dist_halfCoordinate_le (n : ℕ) (a b : ZMod (doubleIndex n+3)) :
    dist (coordinateCircle n (halfCoordinate n a)) (coordinateCircle n (halfCoordinate n b)) ≤
      dist (coordinateCircle (doubleIndex n) a) (coordinateCircle (doubleIndex n) b) := by
  rcases le_total b.val a.val with h | h
  · exact dist_halfCoordinate_le_of_le n a b h
  · simpa only [dist_comm] using dist_halfCoordinate_le_of_le n b a h

def halfLink {d n : ℕ} (l : Link d (doubleIndex n)) : Link d n :=
  (fun i => halfCoordinate n (l.1 i), l.2)

theorem dist_halfLink_le {d n : ℕ} (l k : Link d (doubleIndex n)) :
    dist (halfLink l) (halfLink k) ≤ dist l k := by
  rw [dist_link_eq]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  exact (dist_halfCoordinate_le n (l.1 i) (k.1 i)).trans
    (dist_le_pi_dist (position l) (position k) i)

@[simp] theorem halfLink_blockEdge {d n : ℕ} (l : Link d n) (b : Fin 2) :
    halfLink (blockEdge l b) = l := by
  apply Prod.ext
  · funext i
    change halfCoordinate n ((blockEdge l b).1 i) = l.1 i
    apply ZMod.val_injective
    rw [val_halfCoordinate]
    by_cases hi : i = l.2
    · subst i
      rw [val_blockEdge_direction]
      have hb := b.isLt
      omega
    · simp [blockEdge, step, hi, doubleSite, val_doubleCoordinate]
  · rfl


/-- The retained two-link skeleton is characterized by even transverse coordinates. -/
theorem mem_range_blockPair_iff_transverse_even {d n : ℕ} (l : Link d (doubleIndex n)) :
    l ∈ Set.range (blockPair (d := d) (n := n)) ↔
      ∀ i : Fin d, i ≠ l.2 → (l.1 i).val % 2 = 0 := by
  constructor
  · rintro ⟨k,rfl⟩ i hi
    rcases k with k | k
    · change i ≠ k.2 at hi
      simp [blockPair,blockEdge,step,hi,Ne.symm hi,doubleSite,val_doubleCoordinate]
    · change i ≠ k.2 at hi
      simp [blockPair,blockEdge,step,hi,Ne.symm hi,doubleSite,val_doubleCoordinate]
  · intro h
    let b : Fin 2 := ⟨(l.1 l.2).val % 2,Nat.mod_lt _ (by decide)⟩
    have he : blockEdge (halfLink l) b = l := by
      apply Prod.ext
      · funext i
        apply ZMod.val_injective
        by_cases hi : i=l.2
        · subst i
          change ((blockEdge (halfLink l) b).1 (halfLink l).2).val = (l.1 l.2).val
          rw [val_blockEdge_direction]
          change 2*(halfCoordinate n (l.1 l.2)).val+b.val=(l.1 l.2).val
          rw [val_halfCoordinate]
          dsimp [b]
          omega
        · simp only [blockEdge,halfLink,step,hi,Pi.add_apply,Pi.smul_apply,
            ite_false,smul_zero,add_zero,doubleSite,val_doubleCoordinate,val_halfCoordinate]
          have hh := h i hi
          omega
      · rfl
    by_cases hb : b=0
    · refine ⟨.inl (halfLink l), ?_⟩
      change blockEdge (halfLink l) 0=l
      simpa only [hb] using he
    · have hb' : b=1 := by apply Fin.ext; have := b.isLt; simp only [Fin.ext_iff] at hb; omega
      refine ⟨.inr (halfLink l), ?_⟩
      change blockEdge (halfLink l) 1=l
      simpa only [hb'] using he


end Mettapedia.QuantumTheory.YangMills.WilsonDyadicGeometry

/-! ## Physical spacing of a finite scale change -/

namespace Mettapedia.QuantumTheory.YangMills.WilsonDyadicGeometry
open StrongCouplingCrossing
open Mettapedia.Combinatorics.PolymerGas (polymerDist polymerDist_nonneg)

/-- Physical lattice spacing after a finite number of scale-two blocks. -/
def coarseSpacing (a : ℝ) (j : ℕ) : ℝ := (2 : ℝ)^j * a

theorem coarseSpacing_pos {a : ℝ} (ha : 0 < a) (j : ℕ) : 0 < coarseSpacing a j := by
  unfold coarseSpacing
  positivity

/-- An eliminated scale, indexed backwards from the stopping scale, has
spacing smaller by exactly the corresponding power of two. -/
theorem coarseSpacing_rev (a : ℝ) {j : ℕ} (i : Fin j) :
    coarseSpacing a (Fin.rev i).val * (2 : ℝ)^(i.val+1) = coarseSpacing a j := by
  have he : (Fin.rev i).val + (i.val+1) = j := by
    simp only [Fin.val_rev]
    omega
  unfold coarseSpacing
  rw [mul_right_comm, ← pow_add, he]

/-- The lattice rate at every discarded scale is converted using the
same physical upper stopping scale, without a depth-dependent loss. -/
theorem decay_scale_le_stopping {η a rMax D : ℝ} (hη : 0 ≤ η) (ha : 0 < a)
    {j : ℕ} (hr : coarseSpacing a j ≤ rMax) (hD : 0 ≤ D) (i : Fin j) :
    Real.exp (-(η / coarseSpacing a (Fin.rev i).val) * D) ≤
      Real.exp (-((η/rMax)*D) * (2 : ℝ)^(i.val+1)) := by
  have hs := coarseSpacing_pos ha (Fin.rev i).val
  have hm := (coarseSpacing_pos ha j).trans_le hr
  have hp : 0 < (2 : ℝ)^(i.val+1) := by positivity
  have hsp : coarseSpacing a (Fin.rev i).val * (2 : ℝ)^(i.val+1) ≤ rMax := by
    rw [coarseSpacing_rev]
    exact hr
  have hrate : (η/rMax)*(2 : ℝ)^(i.val+1) ≤ η / coarseSpacing a (Fin.rev i).val := by
    apply (le_div_iff₀ hs).mpr
    have hh := mul_le_mul_of_nonneg_left hsp (div_nonneg hη hm.le)
    rw [div_mul_cancel₀ _ hm.ne'] at hh
    nlinarith
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hrate hD]

/-- Physical separation is measured between the anchors of coarse supports. -/
def physicalSeparation {d n : ℕ} (a : ℝ) (j : ℕ) (S T : Finset (Link d n)) : ℝ :=
  coarseSpacing a j * polymerDist S T

theorem physicalSeparation_nonneg {d n : ℕ} {a : ℝ} (ha : 0 ≤ a) (j : ℕ)
    (S T : Finset (Link d n)) : 0 ≤ physicalSeparation a j S T := by
  exact mul_nonneg (mul_nonneg (by positivity) ha) (polymerDist_nonneg S T)

theorem physical_anchor_distance {d n : ℕ} (a : ℝ) (j : ℕ) (l k : Link d n) :
    a * dist (scaleAnchor j l) (scaleAnchor j k) = coarseSpacing a j * dist l k := by
  rw [dist_scaleAnchor]
  unfold coarseSpacing
  ring

theorem decay_eq_physical {d n : ℕ} (η : ℝ) {a : ℝ} (ha : 0 < a) (j : ℕ)
    (S T : Finset (Link d n)) :
    Real.exp (-η * polymerDist S T) =
      Real.exp (-(η / coarseSpacing a j) * physicalSeparation a j S T) := by
  congr 1
  unfold physicalSeparation
  field_simp [(coarseSpacing_pos ha j).ne']

/-- Conversion for any nonnegative lattice distance, including anchor and
support distances. A fixed upper stopping scale gives a fixed physical rate. -/
theorem decay_distance_le_physical {η a rMax D : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (j : ℕ)
    (hr : coarseSpacing a j ≤ rMax) (hD : 0 ≤ D) :
    Real.exp (-η * D) ≤ Real.exp (-(η / rMax) * (coarseSpacing a j * D)) := by
  have hm : 0 < rMax := (coarseSpacing_pos ha j).trans_le hr
  have he := mul_le_mul_of_nonneg_left hr (div_nonneg hη hm.le)
  rw [div_mul_cancel₀ _ hm.ne'] at he
  have h := mul_le_mul_of_nonneg_right he hD
  apply Real.exp_le_exp.mpr
  nlinarith

theorem decay_le_physical {d n : ℕ} {η a rMax : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (j : ℕ)
    (hr : coarseSpacing a j ≤ rMax) (S T : Finset (Link d n)) :
    Real.exp (-η * polymerDist S T) ≤
      Real.exp (-(η / rMax) * physicalSeparation a j S T) :=
  decay_distance_le_physical hη ha j hr (polymerDist_nonneg S T)

/-- Finer scales see exponentially larger lattice separations at a fixed
physical stopping scale. Uniform per-scale amplitudes therefore suffice
away from the diagonal; this bound is independent of the number of scales. -/
theorem dyadic_exp_sum_le (j : ℕ) {x δ : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) :
    (∑ k : Fin j, Real.exp (-x * (2 : ℝ)^(k.val+1))) ≤
      Real.exp (-x) * Real.exp (-δ) / (1-Real.exp (-δ)) := by
  have hx0 : 0 ≤ x := hδ.le.trans hx
  have hr0 : 0 ≤ Real.exp (-δ) := (Real.exp_pos _).le
  have hr1 : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs : (∑ k ∈ range j, Real.exp (-δ)^k) ≤ (1-Real.exp (-δ))⁻¹ := by
    apply ((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (range j)
      (fun k _ => pow_nonneg hr0 k)).trans_eq
    exact tsum_geometric_of_lt_one hr0 hr1
  rw [Fin.sum_univ_eq_sum_range (fun k => Real.exp (-x * (2 : ℝ)^(k+1))) j]
  calc
    _ ≤ ∑ k ∈ range j, Real.exp (-x) * Real.exp (-δ)^(k+1) := by
      apply sum_le_sum
      intro k _
      have hn : k+2 ≤ 2^(k+1) := by
        simpa only [Nat.add_assoc] using Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := k+1))
      have hp : (k : ℝ)+2 ≤ (2 : ℝ)^(k+1) := by exact_mod_cast hn
      calc
        _ ≤ Real.exp (-x + ((k+1 : ℕ) : ℝ)*(-δ)) := by
          apply Real.exp_le_exp.mpr
          push_cast
          nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hp),
            mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ (k : ℝ)+1 by positivity)]
        _ = _ := by rw [Real.exp_add, Real.exp_nat_mul]
    _ = Real.exp (-x) * Real.exp (-δ) * (∑ k ∈ range j, Real.exp (-δ)^k) := by
      simp only [pow_succ]
      rw [← mul_sum, ← sum_mul]
      ring
    _ ≤ Real.exp (-x) * Real.exp (-δ) * (1-Real.exp (-δ))⁻¹ :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by rw [div_eq_mul_inv]

end Mettapedia.QuantumTheory.YangMills.WilsonDyadicGeometry

section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Finset MeasureTheory
open scoped Classical BigOperators

namespace Mettapedia.QuantumTheory.YangMills.WilsonDyadicGeometry.CyclicCells

/-- A periodic side is split into intervals of length two, with one terminal
interval of length three when the side is odd. -/
def width (L : ℕ) (c : Fin (L/2)) : ℕ :=
  if c.val+1=L/2 then L-2*c.val else 2

lemma width_bounds (L : ℕ) (c : Fin (L/2)) : 2≤width L c ∧ width L c≤3 := by
  have hc := c.isLt
  dsimp [width]
  split_ifs <;> omega

lemma width_endpoint (L : ℕ) (c : Fin (L/2)) : 2*c.val+width L c≤L := by
  have hc := c.isLt
  dsimp [width]
  split_ifs <;> omega

lemma width_le_remaining (L : ℕ) (c : Fin (L/2)) : width L c≤L-2*c.val := by
  have hc := c.isLt
  dsimp [width]
  split_ifs <;> omega

/-- The fine coordinate corresponding to a cell and its local coordinate. -/
def encode (L : ℕ) (x : Σ c : Fin (L/2),Fin (width L c)) : Fin L :=
  ⟨2*x.1.val+x.2.val,by have h:=width_endpoint L x.1;have hb:=x.2.isLt;omega⟩

lemma encode_injective (L : ℕ) : Function.Injective (encode L) := by
  rintro ⟨c,b⟩ ⟨c',b'⟩ he
  have hv : 2*c.val+b.val=2*c'.val+b'.val := congrArg Fin.val he
  have hc:=c.isLt
  have hc':=c'.isLt
  have hb:=b.isLt
  have hb':=b'.isLt
  have hcval : c.val=c'.val := by
    by_cases hlast : c.val+1=L/2 <;> by_cases hlast' : c'.val+1=L/2
    · omega
    · have hb'2 : b'.val<2 := by simpa only [width,ite_eq_right hlast'] using hb'
      omega
    · have hb2 : b.val<2 := by simpa only [width,ite_eq_right hlast] using hb
      omega
    · have hb2 : b.val<2 := by simpa only [width,ite_eq_right hlast] using hb
      have hb'2 : b'.val<2 := by simpa only [width,ite_eq_right hlast'] using hb'
      omega
  have hcEq : c=c' := Fin.ext hcval
  subst c'
  have hbEq : b=b' := Fin.ext (by omega)
  subst b'
  rfl

lemma encode_surjective {L : ℕ} (hL : 2≤L) : Function.Surjective (encode L) := by
  intro x
  let c : Fin (L/2) := ⟨min (x.val/2) (L/2-1),by have hx:=x.isLt;omega⟩
  have hc0 : 2*c.val≤x.val := by dsimp [c];omega
  have hb : x.val-2*c.val<width L c := by
    have hx:=x.isLt
    dsimp [width,c]
    split_ifs <;> omega
  refine ⟨⟨c,⟨x.val-2*c.val,hb⟩⟩,?_⟩
  apply Fin.ext
  dsimp [encode]
  omega

/-- The exact finite coordinate bijection; no padding or discarded sites. -/
def coordinateEquiv {L : ℕ} (hL : 2≤L) :
    (Σ c : Fin (L/2),Fin (width L c)) ≃ Fin L :=
  Equiv.ofBijective (encode L) ⟨encode_injective L,encode_surjective hL⟩

lemma sum_width {L : ℕ} (hL : 2≤L) : (∑c : Fin (L/2),width L c)=L := by
  have h:=Fintype.card_congr (coordinateEquiv hL)
  simpa only [Fintype.card_sigma,Fintype.card_fin] using h

lemma four_dimensional_ratio {L : ℕ} (hL : 2≤L) : 16*(L/2)^4≤L^4 := by
  have h : 2*(L/2)≤L := by omega
  have hp:=Nat.pow_le_pow_left h 4
  simpa only [Nat.mul_pow] using hp

lemma local_cell_card_le (L : ℕ) (c : Fin 4 → Fin (L/2)) :
    Fintype.card (∀i : Fin 4,Fin (width L (c i)))≤81 := by
  simp only [Fintype.card_pi,Fintype.card_fin]
  apply le_trans (Finset.prod_le_prod' (fun i _ => (width_bounds L (c i)).2))
  norm_num

lemma local_cell_card_ge (L : ℕ) (c : Fin 4 → Fin (L/2)) :
    16≤Fintype.card (∀i : Fin 4,Fin (width L (c i))) := by
  simp only [Fintype.card_pi,Fintype.card_fin]
  have h:=Finset.prod_le_prod' (s:=Finset.univ) (fun i _ => (width_bounds L (c i)).1)
  norm_num at h ⊢
  exact h


/-- Periodic successor, including the one-cell coarse endpoint. -/
def next {L : ℕ} (hL : 0<L) (x : Fin L) : Fin L :=
  ⟨(x.val+1)%L,Nat.mod_lt _ hL⟩

lemma next_val {L : ℕ} (hL : 0<L) (x : Fin L) : (next hL x).val=(x.val+1)%L := rfl

lemma encode_next_internal {L : ℕ} (hL : 2≤L) (c : Fin (L/2)) (b : Fin (width L c))
    (hb : b.val+1<width L c) :
    next (by omega : 0<L) (encode L ⟨c,b⟩)=encode L ⟨c,⟨b.val+1,hb⟩⟩ := by
  apply Fin.ext
  have hw:=width_endpoint L c
  change (2*c.val+b.val+1)%L=2*c.val+(b.val+1)
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

lemma encode_next_boundary {L : ℕ} (hL : 2≤L) (c : Fin (L/2)) (b : Fin (width L c))
    (hb : b.val+1=width L c) :
    next (by omega : 0<L) (encode L ⟨c,b⟩)=
      encode L ⟨next (by omega : 0<L/2) c,
        ⟨0,by have h:= (width_bounds L (next (by omega : 0<L/2) c)).1;omega⟩⟩ := by
  apply Fin.ext
  have hc:=c.isLt
  change (2*c.val+b.val+1)%L=2*((c.val+1)%(L/2))+0
  by_cases hlast : c.val+1=L/2
  · have hb' : b.val+1=L-2*c.val := by simpa only [width,ite_eq_left hlast] using hb
    have he : 2*c.val+b.val+1=L := by omega
    rw [he,hlast,Nat.mod_self,Nat.mod_self]
  · have hb' : b.val+1=2 := by simpa only [width,ite_eq_right hlast] using hb
    rw [Nat.mod_eq_of_lt (by omega : 2*c.val+b.val+1<L),
      Nat.mod_eq_of_lt (by omega : c.val+1<L/2)]
    omega

/-- Coordinate decomposition of every site in a periodic four-dimensional lattice. -/
def siteEquiv {L : ℕ} (hL : 2≤L) :
    (Σ c : Fin 4 → Fin (L/2),∀i : Fin 4,Fin (width L (c i))) ≃ (Fin 4 → Fin L) where
  toFun x i := coordinateEquiv hL ⟨x.1 i,x.2 i⟩
  invFun x := ⟨fun i => ((coordinateEquiv hL).symm (x i)).1,
    fun i => ((coordinateEquiv hL).symm (x i)).2⟩
  left_inv := by
    rintro ⟨c,b⟩
    exact congrArg (fun X : Fin 4 → (Σ a : Fin (L/2),Fin (width L a)) =>
      (⟨fun i => (X i).1,fun i => (X i).2⟩ :
        Σ a : Fin 4 → Fin (L/2),∀i : Fin 4,Fin (width L (a i))))
      (funext (fun i => (coordinateEquiv hL).symm_apply_apply ⟨c i,b i⟩))
  right_inv := by
    intro x
    funext i
    exact (coordinateEquiv hL).apply_symm_apply (x i)

@[simp] lemma siteEquiv_apply {L : ℕ} (hL : 2≤L)
    (x : Σ c : Fin 4 → Fin (L/2),∀i : Fin 4,Fin (width L (c i))) (i : Fin 4) :
    (siteEquiv hL x i).val=2*(x.1 i).val+(x.2 i).val := rfl

/-- The final cell width is the only adjustment needed for odd side lengths. -/
lemma width_eq_two_of_even {L : ℕ} (hL : Even L) (c : Fin (L/2)) : width L c=2 := by
  obtain ⟨k,hk⟩ := hL
  have hc:=c.isLt
  dsimp [width]
  split_ifs <;> omega

end Mettapedia.QuantumTheory.YangMills.WilsonDyadicGeometry.CyclicCells

end
