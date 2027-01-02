import Mettapedia.QuantumTheory.YangMills.SU2CenteredEvolution
import Mettapedia.QuantumTheory.YangMills.TransferPurity

/-!
# The Wilson spectrum with unequal spatial periods

Split a four-dimensional box at a specified time coordinate. The three
spatial translations may act on any finite abelian group. The spatial
operator and its basis are independent of the time period. This permits
changing the time direction between successive changes of shape.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2RectangularTrace

open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential)
open SU2CenteredBlock CenteredConnectors CenteredWords
open WilsonBianchi (potential_inverse potential_conjugate)
open StrongCouplingCrossing (Plane)
open StrongCouplingTransferGap.WilsonFinite (planeEquiv)
open CompactTransferGap

abbrev Row (X : Type) := X × Fin 3 → SU2
abbrev Times (X : Type) := X → SU2

variable {X : Type} [AddCommGroup X] (e : Fin 3 → X) {T : ℕ}

def frame (T : ℕ) : Axis → ZMod T × X :=
  Fin.cases (1,0) (fun i => (0,e i))

def assemble (U : ZMod T → Row X) (g : ZMod T → Times X) :
    Field (ZMod T × X) SU2 :=
  fun l => Fin.cases (g l.1.1 l.1.2) (fun i => U l.1.1 (l.1.2,i)) l.2

variable [Fintype X]

def surface (U : Row X) : ℝ :=
  ∑ p : Plane 3, ∑ x, potential (U (x,p.1.1) * U (x+e p.1.1,p.1.2) *
    (U (x+e p.1.2,p.1.1))⁻¹ * (U (x,p.1.2))⁻¹)

def crossing (U V : Row X) (g : Times X) : ℝ :=
  ∑ i, ∑ x, potential (g x * V (x,i) * (g (x+e i))⁻¹ * (U (x,i))⁻¹)

def edge (β : ℝ) (U V : Row X) (g : Times X) : ℝ :=
  Real.exp (-β * (surface e U / 2 + surface e V / 2 + crossing e U V g))

theorem reverse (β : ℝ) (U V : Row X) (g : Times X) :
    edge e β V U (fun x => (g x)⁻¹) = edge e β U V g := by
  have hc : crossing e V U (fun x => (g x)⁻¹) = crossing e U V g := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
    have he : (g x)⁻¹ * U (x,i) * ((g (x+e i))⁻¹)⁻¹ * (V (x,i))⁻¹ =
        (g x)⁻¹ * (g x * V (x,i) * (g (x+e i))⁻¹ * (U (x,i))⁻¹)⁻¹ * ((g x)⁻¹)⁻¹ := by
      group
    rw [he, potential_conjugate, potential_inverse]
  rw [edge, edge, hc, add_comm (surface e V / 2)]

def kernel (β : ℝ) : C(Row X × Row X, ℝ) :=
  ProductMeasure.partialIntegral (volume : Measure (Times X))
    ⟨fun p => edge e β p.1.1 p.1.2 p.2, by unfold edge surface crossing; fun_prop⟩

theorem symmetric (β : ℝ) (U V : Row X) :
    kernel e β (U,V) = kernel e β (V,U) := by
  have hi : MeasurePreserving (fun g : Times X => fun x => (g x)⁻¹) volume volume :=
    measurePreserving_pi (fun _ => volume) (fun _ => volume)
      (fun _ => ⟨measurable_inv,WilsonCompact.map_inv_eq_of_leftInvariant volume⟩)
  have he := hi.integral_comp (MeasurableEquiv.inv (Times X)).measurableEmbedding (edge e β V U)
  change (∫ g, edge e β U V g) = ∫ g, edge e β V U g
  simpa only [Function.comp_def, reverse] using he

variable [NeZero T]

theorem action_split (U : ZMod T → Row X) (g : ZMod T → Times X) :
    action (frame e T) (assemble U g) =
      (∑ t, crossing e (U t) (U (t+1)) (g t)) + ∑ t, surface e (U t) := by
  unfold action
  rw [← Equiv.sum_comp (planeEquiv 3), Fintype.sum_sum_type]
  simp only [planeCost,Fintype.sum_prod_type]
  have ht (i : Fin 3) : planeEquiv 3 (.inl i) = ⟨(0,i.succ), by simp⟩ := rfl
  have hs (p : Plane 3) : planeEquiv 3 (.inr p) =
      ⟨(p.1.1.succ,p.1.2.succ), by simpa using p.2⟩ := rfl
  simp only [ht,hs,face,CenteredWords.read,delta, Bool.false_eq_true, ite_false,frame,
    Fin.cases_zero, Fin.cases_succ,assemble,Prod.fst_add,Prod.snd_add,add_zero]
  congr 1
  · exact sum_comm
  · exact sum_comm

theorem density_split (β : ℝ) (U : ZMod T → Row X) (g : ZMod T → Times X) :
    wilson (frame e T) β (assemble U g) =
      ∏ t, edge e β (U t) (U (t+1)) (g t) := by
  change Real.exp (-β * action _ _) = _
  rw [action_split]
  simp only [edge, ← Real.exp_sum, ← mul_sum, sum_add_distrib, ← sum_div]
  have hs : ∑ t, surface e (U (t+1)) = ∑ t, surface e (U t) :=
    Equiv.sum_comp (Equiv.addRight 1) (fun t => surface e (U t))
  rw [hs]
  refine congrArg Real.exp ?_
  ring


def index (T : ℕ) (X : Type) :
    (ZMod T × X × Fin 3) ⊕ (ZMod T × X) ≃ (ZMod T × X) × Axis where
  toFun := fun l => match l with
    | .inl (t,x,i) => ((t,x),i.succ)
    | .inr (t,x) => ((t,x),0)
  invFun := fun l => Fin.cases (.inr l.1) (fun i => .inl (l.1.1,l.1.2,i)) l.2
  left_inv := by rintro (⟨t,x,i⟩ | ⟨t,x⟩) <;> rfl
  right_inv := by rintro ⟨⟨t,x⟩,i⟩; cases i using Fin.cases <;> rfl

def split (T : ℕ) (X : Type) :
    (ZMod T → Row X) × (ZMod T → Times X) ≃ᵐ Field (ZMod T × X) SU2 :=
  (((MeasurableEquiv.curry (ZMod T) (X × Fin 3) SU2).symm.prodCongr
     (MeasurableEquiv.curry (ZMod T) X SU2).symm).trans
     (MeasurableEquiv.sumPiEquivProdPi (fun _ => SU2)).symm).trans
    (MeasurableEquiv.piCongrLeft (fun _ => SU2) (index T X))

omit [NeZero T] [AddCommGroup X] [Fintype X] in
theorem split_apply (p : (ZMod T → Row X) × (ZMod T → Times X)) :
    split T X p = assemble p.1 p.2 := by
  funext l
  rcases l with ⟨⟨t,x⟩,i⟩
  let a := (MeasurableEquiv.sumPiEquivProdPi (fun _ => SU2)).symm
    (Function.uncurry p.1, Function.uncurry p.2)
  cases i using Fin.cases with
  | zero =>
    exact MeasurableEquiv.piCongrLeft_apply_apply (index T X) (β := fun _ => SU2)
      a (.inr (t,x))
  | succ i =>
    exact MeasurableEquiv.piCongrLeft_apply_apply (index T X) (β := fun _ => SU2)
      a (.inl (t,x,i))

omit [AddCommGroup X] in
theorem split_preserving :
    MeasurePreserving (split T X) (volume.prod volume) volume :=
  (measurePreserving_piCongrLeft (fun _ => (volume : Measure SU2)) (index T X)).comp
    ((measurePreserving_sumPiEquivProdPi_symm (fun _ => (volume : Measure SU2))).comp
      ((ProductMeasure.measurePreserving_uncurry (volume : Measure SU2)).prod
        (ProductMeasure.measurePreserving_uncurry (volume : Measure SU2))))

def integral (T : ℕ) [NeZero T] (β : ℝ) :=
  ∫ W, wilson (frame e T) β W

theorem integral_product (β : ℝ) :
    integral e T β = ∫ U : ZMod T → Row X, ∏ t, kernel e β (U t,U (t+1)) := by
  unfold integral
  rw [← split_preserving.integral_comp']
  simp_rw [split_apply,density_split]
  have hc : Continuous (fun p : (ZMod T → Row X) × (ZMod T → Times X) =>
      ∏ t, edge e β (p.1 t) (p.1 (t+1)) (p.2 t)) := by
    unfold edge surface crossing
    fun_prop
  rw [integral_prod _ (IntegralKernel.integrable_continuous_fun _ hc)]
  apply integral_congr_ae
  filter_upwards with U
  exact integral_fintype_prod_eq_prod (fun t => edge e β (U t) (U (t+1)))


/-- The basis does not depend on the time period. -/
theorem even_spectrum (β : ℝ) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ (IntegralKernel.Hilbert (volume : Measure (Row X))))
      (a : ι → ℝ), (∀ i, IntegralKernel.operator volume (kernel e β) (b i) = a i • b i) ∧
        ∀ T : ℕ, ∀ [NeZero T], Even T →
          HasSum (fun i => (a i) ^ T) (integral e T β) := by
  obtain ⟨ι, b, a, he, ht⟩ :=
    IntegralKernel.even_trace volume (kernel e β) (symmetric e β)
  refine ⟨ι, b, a, he, fun N hN h => ?_⟩
  obtain ⟨k,hk⟩ := h
  have hn := NeZero.ne N
  let j := k-1
  have he : N = 2*(j+1) := by unfold j; omega
  have hc := ProductMeasure.integral_cycle_length volume (kernel e β)
    j j (show N = (j+1)+(j+1) by omega) 1
  simp only [ContinuousMap.one_apply, one_mul] at hc
  rw [integral_product, volume_pi, hc, he]
  exact ht j

def shape (T : ℕ) (n : Fin 3 → ℕ) : Axis → ℕ := Fin.cons T n

instance shape_ne (T : ℕ) (n : Fin 3 → ℕ) [NeZero T] [∀ i, NeZero (n i)]
    (i : Axis) : NeZero (shape T n i) := by
  cases i using Fin.cases with
  | zero => exact (inferInstance : NeZero T)
  | succ j => exact (inferInstance : NeZero (n j))

abbrev Space (n : Fin 3 → ℕ) := ∀ j, ZMod (n j)

def basis (n : Fin 3 → ℕ) (i : Fin 3) : Space n :=
  fun j => if j = i then 1 else 0

def join (T : ℕ) (n : Fin 3 → ℕ) : ZMod T × Space n ≃ Box (shape T n) :=
  Fin.consEquiv (fun i => ZMod (shape T n i))

open V14HypercubicFDCensus (Hypercubic4)

def straight : Hypercubic4 := ⟨Equiv.refl _,fun _ => false⟩

omit [NeZero T] in
theorem join_respects (n : Fin 3 → ℕ) :
    Respects straight (frame (basis n) T) (unit (shape T n)) (join T n) := by
  rintro ⟨t,x⟩ ⟨i,b⟩
  funext j
  have h0 (p : ZMod T × Space n) : join T n p 0 = p.1 := rfl
  have hs (p : ZMod T × Space n) (i : Fin 3) : join T n p i.succ = p.2 i := rfl
  have hz (i : Fin 3) : 0 ≠ i.succ := (Fin.succ_ne_zero i).symm
  cases b <;> cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [delta,frame,basis,letter,straight,unit,h0,hs,hz] <;> first | rfl | exact (add_zero _).symm


/-- Four independent periods and product probability Haar. -/
def Z (β : ℝ) (n : Axis → ℕ) [∀ i, NeZero (n i)] :=
  ∫ W, wilson (unit n) β W

theorem positive (β : ℝ) (n : Axis → ℕ) [∀ i, NeZero (n i)] :
    0 < Z β n :=
  WilsonBlockElimination.partition_pos volume (wilson (unit n) β) (fun _ => Real.exp_pos _)

theorem change_frame {Y : Type} [AddCommGroup Y] [Fintype Y] (β : ℝ)
    {f : Axis → X} {g : Axis → Y} {h : Hypercubic4} {S : X ≃ Y}
    (hs : Respects h f g S) :
    (∫ U, wilson f β U) = ∫ V, wilson g β V := by
  have hm := preserving_pull h g S
  have he := integral_map_of_stronglyMeasurable
    (μ := (volume : Measure (Field Y SU2))) hm.measurable
    (wilson f β).continuous.stronglyMeasurable
  rw [hm.map_eq] at he
  refine he.trans (integral_congr_ae (Filter.Eventually.of_forall fun V => ?_))
  exact congrArg (fun t => Real.exp (-β*t)) (action_pull hs V)

theorem permute (β : ℝ) (n m : Axis → ℕ) [∀ i, NeZero (n i)] [∀ i, NeZero (m i)]
    (p : Equiv.Perm Axis) (hp : ∀ i, n i = m (p i)) :
    Z β n = Z β m :=
  change_frame β (motion_respects ⟨p,fun _ => false⟩ hp 0)

theorem time_first (β : ℝ) (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] :
    Z β (shape T n) = integral (basis n) T β :=
  (change_frame β (join_respects n)).symm

variable (β : ℝ) (n : Fin 3 → ℕ) [∀ i, NeZero (n i)]

theorem spectrum :
    ∃ (ι : Type) (a : ι → ℝ), ∀ T : ℕ, ∀ [NeZero T], Even T →
      HasSum (fun i => (a i) ^ T) (Z β (shape T n)) := by
  obtain ⟨ι, _, a, _, he⟩ := even_spectrum (basis n) β
  refine ⟨ι,a, fun t _ ht => ?_⟩
  rw [time_first]
  exact he t ht


/-- Relabel the axes before choosing the common spectrum. -/
theorem spectrum_at (m : Axis → ℕ) [∀ j, NeZero (m j)] (i : Axis) :
    ∃ (ι : Type) (a : ι → ℝ), ∀ k : Axis → ℕ, ∀ [∀ j, NeZero (k j)],
      (∀ j, j ≠ i → k j = m j) → Even (k i) →
      HasSum (fun l => (a l) ^ (k i)) (Z β k) := by
  let p := Equiv.swap 0 i
  let r (j : Fin 3) := m (p j.succ)
  obtain ⟨ι, a, ha⟩ := spectrum β r
  refine ⟨ι,a, fun k _ he hk => ?_⟩
  have ht : ∀ j, shape (k i) r j = k (p j) := by
    intro j
    cases j using Fin.cases with
    | zero => simp [p,shape]
    | succ j =>
      have hn : p j.succ ≠ i := by
        rw [← show p 0 = i by simp [p], Ne, p.injective.eq_iff]
        exact Fin.succ_ne_zero _
      exact (he _ hn).symm
  rw [← permute β _ _ p ht]
  exact ha (k i) hk

/-- Linear scale of a full schedule in fine units. -/
def factor (r : Schedule) : ℕ := (r.map (fun p => 2*p.1+1)).prod

theorem lengths (m : Axis → ℕ) (r : Schedule) (i : Axis) :
    periods m r i = factor r * m i := by
  induction r generalizing m with
  | nil => simp [periods,factor]
  | cons p r ih =>
    rcases p with ⟨k,s⟩
    rw [periods,ih]
    simp only [factor,List.map_cons,List.prod_cons,dilate]
    ring

/-- The integral is taken over only the final links. -/
def partition (r : Schedule) (m : Axis → ℕ) [∀ j, NeZero (m j)] :=
  ∫ V, evolve β m r V

theorem partition_eq (r : Schedule) (m : Axis → ℕ) [∀ j, NeZero (m j)] :
    partition β r m = Z β (periods m r) :=
  evolve_partition β m r

theorem partition_pos (r : Schedule) (m : Axis → ℕ) [∀ j, NeZero (m j)] :
    0 < partition β r m := by rw [partition_eq]; exact positive _ _

/-- One spectrum for a whole family of generated partition functions.
The fine eigenvalues are raised to the product of the block sides. -/
theorem generated_spectrum (r : Schedule) (m : Axis → ℕ) [∀ j, NeZero (m j)] (i : Axis) :
    ∃ (ι : Type) (a : ι → ℝ), ∀ k : Axis → ℕ, ∀ [∀ j, NeZero (k j)],
      (∀ j, j ≠ i → k j = m j) → Even (k i) →
      HasSum (fun l => ((a l) ^ factor r) ^ (k i)) (partition β r k) := by
  obtain ⟨ι,a,ha⟩ := spectrum_at β (periods m r) i
  refine ⟨ι,a, fun k _ he hk => ?_⟩
  have ht (j) (hj : j ≠ i) : periods k r j = periods m r j := by
    rw [lengths, lengths, he j hj]
  have hw : Even (periods k r i) := by rw [lengths]; exact hk.mul_left _
  rw [partition_eq]
  have hu := ha (periods k r) ht hw
  simp_rw [lengths k r i, pow_mul] at hu
  exact hu


variable (r : Schedule) (i : Axis) {x y : Axis → ℕ} [∀ j, NeZero (x j)] [∀ j, NeZero (y j)]

/-- One-sided monotonicity at fixed spatial periods, with the time
coordinate chosen freely. Both integrals are over the generated law. -/
theorem period_increase (hxy : ∀ j, j ≠ i → y j = x j)
    (hx : Even (x i)) (hy : Even (y i)) {h : ℝ} (hh : 0 < h)
    (he : (x i : ℝ)*(1+h) = y i) :
    Real.log (partition β r y) ≤ (1+h) * Real.log (partition β r x) := by
  obtain ⟨ι, a, ht⟩ := generated_spectrum β r x i
  have hw (l) : 0 ≤ (a l ^ factor r) ^ x i := hx.pow_nonneg _
  have hp (l) : ((a l ^ factor r)^x i)^(1+h) = (a l ^ factor r)^y i := by
    rw [← abs_of_nonneg (hw l), abs_pow, ← Real.rpow_natCast_mul (abs_nonneg _),
      he, Real.rpow_natCast, ← abs_pow, abs_of_nonneg (hy.pow_nonneg _)]
  have hu := ht x (fun _ _ => rfl) hx
  have hc : HasSum (fun l => ((a l ^ factor r)^x i)^(1+h)) (partition β r y) := by
    simp_rw [hp]
    exact ht y hxy hy
  have hk := TransferDefect.Stretch.power_le hh hw hu (partition_pos β r x) hc
  rw [← Real.log_le_log_iff (partition_pos β r y) (Real.rpow_pos_of_pos
      (partition_pos β r x) _), Real.log_rpow (partition_pos β r x)] at hk
  exact hk

/-- The four reads required for an increase of a single period in the
purity comparison. There are no restrictions on the relative spatial lengths. -/
theorem read {u v : Axis → ℕ} [∀ j, NeZero (u j)] [∀ j, NeZero (v j)]
    (hu : ∀ j, j ≠ i → u j = x j) (hy : ∀ j, j ≠ i → y j = x j)
    (hv : ∀ j, j ≠ i → v j = x j) (h0 : Even (u i)) (h1 : Even (y i))
    (h2 : u i * 2 = x i) (h3 : x i * 2 = v i)
    {h : ℝ} (hh : 0 < h) (he : (x i : ℝ)*(1+h) = y i) :
    TransferDefect.Purity.Read h (partition β r u) (partition β r x)
      (partition β r y) (partition β r v) := by
  obtain ⟨ι, a, ht⟩ := generated_spectrum β r x i
  have hx : Even (x i) := by rw [← h2]; exact h0.mul_right _
  have hv' : Even (v i) := by rw [← h3]; exact hx.mul_right _
  refine TransferDefect.Purity.Read.even (fun l => a l ^ factor r) (u i) (y i) h0 h1 hh
    ?_ (partition_pos β r u) (partition_pos β r x) (partition_pos β r y)
    (ht u hu h0) ?_ (ht y hy h1) ?_
  · rw [← h2] at he
    push_cast at he
    exact he
  · rw [h2]
    exact ht x (fun _ _ => rfl) hx
  · rw [h2,h3]
    exact ht v hv hv'

end Mettapedia.QuantumTheory.YangMills.SU2RectangularTrace
