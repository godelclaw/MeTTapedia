import Mettapedia.QuantumTheory.YangMills.TwistDichotomy
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCenter

/-!
# Twisted Wilson traces on rectangles

Place each sign at the zeros of its two coordinates, with arbitrary
transverse position. In a frame with distinguished time coordinate, three
signs change the slice energy and the other three act on just one bond.
The same Haar kernel works for every time length and temporal sign.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2TwistTrace

open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential)
open SU2CenteredBlock CenteredConnectors
open CenteredWords (Field Respects pull delta)
open WilsonBianchi (potential_inverse potential_conjugate)
open StrongCouplingCrossing (Plane)
open StrongCouplingTransferGap.WilsonFinite (planeEquiv)
open CompactTransferGap
open SU2RectangularTrace (Row Times frame assemble split_preserving split_apply
  basis shape join_respects)
open TwistPlanes (Label Bit Electric Magnetic perm)
open SU2PurityTest (mesh Size)
open SU2WilsonAveragedCenter (minusOne minusOne_mem_center minusOne_mul_self)

def central (b : Bit) : SU2 := if b = 0 then 1 else minusOne

@[simp] theorem central_zero : central 0 = 1 := by simp [central]

theorem central_add (b c : Bit) : central (b+c) = central b * central c := by
  by_cases hb : b = 0
  · simp [hb]
  by_cases hc : c = 0
  · simp [hc]
  have hu (u : Bit) : u = 0 ∨ u = 1 := by fin_cases u <;> first | exact Or.inl rfl | exact Or.inr rfl
  have h : b+c = 0 := by rw [(hu b).resolve_left hb,(hu c).resolve_left hc]; decide
  simp [central, hb, hc, h, minusOne_mul_self]

theorem central_mul (b : Bit) (x : SU2) : central b * x = x * central b := by
  unfold central
  split
  · simp
  · exact (Subgroup.mem_center_iff.mp minusOne_mem_center x).symm

theorem twice (b : Bit) : b+b=0 := by fin_cases b <;> decide

@[simp] theorem central_inv (b : Bit) : (central b)⁻¹ = central b := by
  exact inv_eq_of_mul_eq_one_right (by rw [← central_add, twice, central_zero])

theorem central_cancel (b : Bit) (x : SU2) : central b * x * central b = x := by
  rw [central_mul, mul_assoc, ← central_add, twice, central_zero, mul_one]

theorem central_potential (b : Bit) (x : SU2) :
    potential (central b * x⁻¹) = potential (central b * x) := by
  rw [← potential_inverse, mul_inv_rev, inv_inv, central_inv, central_mul]

theorem pair (c d : Bit) (a b u v : SU2) :
    (central c*a) * (central d*b) * (central c*u)⁻¹ * (central d*v)⁻¹ =
    a*b*u⁻¹*v⁻¹ := by
  rw [mul_inv_rev, mul_inv_rev, central_inv, central_inv]
  calc
    _ = central c * (a * (central d*b) * u⁻¹) * central c * (v⁻¹ * central d) := by
      simp only [mul_assoc]
    _ = central d * (a*b*u⁻¹*v⁻¹) * central d := by
      rw [central_cancel, ← mul_assoc a, ← central_mul d a]
      simp only [mul_assoc]
    _ = _ := central_cancel _ _

variable {X Y : Type} [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]

abbrev Signs (X : Type) := Plane 4 → X → Bit

variable (f : C(ℝ,ℝ))

def energy (e : Axis → X) (σ : Signs X) (U : Field X SU2) :=
  ∑ p : Plane 4, ∑ x, f (potential (central (σ p x) *
    face e U x (p.1.1,false) (p.1.2,false)))

def weight (e : Axis → X) (σ : Signs X) : C(Field X SU2,ℝ) :=
  ⟨fun U => Real.exp (-energy f e σ U), by
    simp only [energy,face,CenteredWords.read,Bool.false_eq_true,ite_false]
    fun_prop⟩

def stack (n : Axis → ℕ) (w : Label) : Signs (Box n) :=
  fun p x => if x p.1.1 = 0 ∧ x p.1.2 = 0 then w p else 0

def partition (n : Axis → ℕ) [∀ i, NeZero (n i)] (w : Label) :=
  ∫ U, weight f (unit n) (stack n w) U

def linear (β : ℝ) : C(ℝ,ℝ) := ⟨fun t => β*t, by fun_prop⟩

theorem wilson_partition (β : ℝ) (n : Axis → ℕ) [∀ i, NeZero (n i)] :
    partition (linear β) n 0 = SU2RectangularTrace.Z β n := by
  apply integral_congr_ae
  filter_upwards with U
  change Real.exp (-energy _ _ _ U) = Real.exp (-β * action _ U)
  simp [energy,action,planeCost,linear,stack,mul_sum]

theorem positive (n : Axis → ℕ) [∀ i, NeZero (n i)] (w : Label) :
    0 < partition f n w :=
  WilsonBlockElimination.partition_pos volume (weight f (unit n) (stack n w))
    (fun _ => Real.exp_pos _)

theorem relabel {e : Axis → X} {g : Axis → Y} {r : Equiv.Perm Axis} {S : X ≃ Y}
    (hs : Respects ⟨r,fun _ => false⟩ e g S) {σ : Signs X} {τ : Signs Y}
    (he : ∀ p x, σ p x = τ (perm r p) (S x)) :
    (∫ U, weight f e σ U) = ∫ V, weight f g τ V := by
  have hm := preserving_pull ⟨r,fun _ => false⟩ g S
  have hi := integral_map_of_stronglyMeasurable
    (μ := (volume : Measure (Field Y SU2))) hm.measurable
    (weight f e σ).continuous.stronglyMeasurable
  rw [hm.map_eq] at hi
  refine hi.trans (integral_congr_ae (Filter.Eventually.of_forall fun V => ?_))
  apply congrArg (fun t => Real.exp (-t))
  refine Fintype.sum_equiv (perm r) _ _ fun p => Fintype.sum_equiv S _ _ fun x => ?_
  have hface (i j : Axis) :
      face e (pull ⟨r,fun _ => false⟩ g S V) x (i,false) (j,false) =
      face g V (S x) (r i,false) (r j,false) := by
    simp only [face,hs.read_map,hs _ _]
    rfl
  rw [he,hface]
  generalize τ (perm r p) (S x) = b
  simp only [perm,WilsonReflectionPositivity.Lattice.Frame.planeEquiv,
    Equiv.coe_fn_mk,WilsonReflectionPositivity.Lattice.Frame.planeMap]
  split
  · rfl
  · rw [face_swap g V (S x) (r p.1.1,false) (r p.1.2,false),central_potential]

theorem sorted (r : Equiv.Perm Axis) (p : Plane 4) :
    (perm r p).1 = (r p.1.1,r p.1.2) ∨ (perm r p).1 = (r p.1.2,r p.1.1) := by
  simp only [perm,WilsonReflectionPositivity.Lattice.Frame.planeEquiv,
    Equiv.coe_fn_mk,WilsonReflectionPositivity.Lattice.Frame.planeMap]
  split <;> simp

theorem rotate (n m : Axis → ℕ) [∀ i, NeZero (n i)] [∀ i, NeZero (m i)]
    (r : Equiv.Perm Axis) (hr : ∀ i, n i = m (r i)) (w : Label) :
    partition f n (w ∘ perm r) = partition f m w := by
  refine relabel f (motion_respects ⟨r,fun _ => false⟩ hr 0) ?_
  intro p x
  have hz (i : Axis) : motion ⟨r,fun _ => false⟩ hr 0 x (r i) = 0 ↔ x i = 0 := by
    have hu {a b : ℕ} (h : a = b) (t : ZMod a) :
        orient h false t = 0 ↔ t = 0 := by subst b; rfl
    have hv := motion_apply ⟨r,fun _ => false⟩ hr 0 x i
    rw [Pi.zero_apply,add_zero] at hv
    exact hv.symm ▸ (hu (hr i) (x i))
  simp only [stack,Function.comp_apply]
  rcases sorted r p with hx | hx <;> rw [hx] <;> simp only [hz,and_comm]

abbrev Sites := SU2RectangularTrace.Space

variable (n : Fin 3 → ℕ)

def seam (h : Electric) (U : Row (Sites n)) : Row (Sites n) :=
  fun l => central (if l.1 l.2 = 0 then h l.2 else 0) * U l

variable [∀ j, NeZero (n j)]

def signs : IntegralKernel.SignAction Electric (Row (Sites n)) volume where
  act := seam n
  twice := fun g => funext (fun i => twice (g i))
  zero := by intro x; funext l; simp [seam]
  add := by
    intro g h x; funext l
    by_cases hz : l.1 l.2 = 0 <;> simp [seam,hz,central_add,mul_assoc]
  cont := by intro g; unfold seam; fun_prop
  mp := fun g => measurePreserving_pi (fun _ => volume) (fun _ => volume)
    (fun l : Sites n × Fin 3 =>
      measurePreserving_mul_left volume (central (if l.1 l.2 = 0 then g l.2 else 0)))

def slice (m : Magnetic) (U : Row (Sites n)) :=
  ∑ p : Plane 3, ∑ x : Sites n,
    f (potential (central (if x p.1.1 = 0 ∧ x p.1.2 = 0 then m p else 0) *
      (U (x,p.1.1) * U (x+basis n p.1.1,p.1.2) * (U (x+basis n p.1.2,p.1.1))⁻¹ *
        (U (x,p.1.2))⁻¹)))

theorem slice_seam (m : Magnetic) (h : Electric) (U : Row (Sites n)) :
    slice f n m (seam n h U) = slice f n m U := by
  refine sum_congr rfl fun p _ => sum_congr rfl fun x _ => ?_
  have hne := ne_of_lt p.2
  simp only [seam,Pi.add_apply,basis,hne,Ne.symm hne,ite_false,add_zero,pair]

def across (U V : Row (Sites n)) (g : Times (Sites n)) :=
  ∑ i, ∑ x, f (potential (g x * V (x,i) * (g (x+basis n i))⁻¹ * (U (x,i))⁻¹))

theorem across_seam (h : Electric) (U V : Row (Sites n)) (g : Times (Sites n)) :
    across f n (seam n h U) V g = across f n U (seam n h V) g := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  simp only [seam,mul_inv_rev,central_inv]
  rw [← mul_assoc, ← central_mul, ← mul_assoc (g x), ← central_mul _ (g x)]
  simp only [mul_assoc]

def edge (m : Magnetic) (U V : Row (Sites n)) (g : Times (Sites n)) :=
  Real.exp (-(slice f n m U / 2 + slice f n m V / 2 + across f n U V g))

def kernel (m : Magnetic) : C(Row (Sites n) × Row (Sites n),ℝ) :=
  ProductMeasure.partialIntegral (volume : Measure (Times (Sites n)))
    ⟨fun p => edge f n m p.1.1 p.1.2 p.2, by unfold edge slice across; fun_prop⟩

theorem kernel_pos (m : Magnetic) (p : Row (Sites n) × Row (Sites n)) :
    0 < kernel f n m p := by
  have hj : Continuous (fun q : (Row (Sites n) × Row (Sites n)) × Times (Sites n) =>
      edge f n m q.1.1 q.1.2 q.2) := by unfold edge slice across; fun_prop
  have hp : Continuous (fun g : Times (Sites n) => (p,g)) :=
    continuous_const.prodMk continuous_id
  have hc : Continuous (edge f n m p.1 p.2) := by
    have h := hj.comp hp
    simpa only [Function.comp_def] using! h
  exact WilsonBlockElimination.partition_pos volume
    ⟨edge f n m p.1 p.2, hc⟩ (fun _ => Real.exp_pos _)

theorem commutes (m : Magnetic) : (signs n).Commutes (kernel f n m) := by
  intro h U V
  change (∫ g, edge f n m (seam n h U) V g) = ∫ g, edge f n m U (seam n h V) g
  simp only [edge,slice_seam,across_seam]

theorem symmetric (m : Magnetic) (U V : Row (Sites n)) :
    kernel f n m (U,V) = kernel f n m (V,U) := by
  have hi : MeasurePreserving (fun g : Times (Sites n) => fun x => (g x)⁻¹) volume volume :=
    measurePreserving_pi (fun _ => volume) (fun _ => volume)
      (fun _ => ⟨measurable_inv,WilsonCompact.map_inv_eq_of_leftInvariant volume⟩)
  have he := hi.integral_comp (MeasurableEquiv.inv (Times (Sites n))).measurableEmbedding
    (edge f n m V U)
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)) he
  have hc : across f n V U (fun x => (g x)⁻¹) = across f n U V g := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
    have hr : (g x)⁻¹ * U (x,i) * ((g (x+basis n i))⁻¹)⁻¹ * (V (x,i))⁻¹ =
        (g x)⁻¹ * (g x * V (x,i) * (g (x+basis n i))⁻¹ * (U (x,i))⁻¹)⁻¹ * ((g x)⁻¹)⁻¹ := by
      group
    rw [hr, potential_conjugate, potential_inverse]
  change edge f n m U V g = edge f n m V U (fun x => (g x)⁻¹)
  rw [edge,edge,hc,add_comm (slice f n m V / 2)]

variable {T : ℕ} [NeZero T]

def signsAt (T : ℕ) (w : Label) : Signs (ZMod T × Sites n) :=
  fun p x => stack (shape T n) w p (SU2RectangularTrace.join T n x)

theorem time_first (w : Label) :
    partition f (shape T n) w = ∫ V, weight f (frame (basis n) T) (signsAt n T w) V := by
  symm
  refine relabel f (r := Equiv.refl _) (join_respects n) ?_
  intro p x
  have he : perm (Equiv.refl _) p = p := by
    simp [perm,WilsonReflectionPositivity.Lattice.Frame.planeEquiv,
      WilsonReflectionPositivity.Lattice.Frame.planeMap,p.2]
  rw [he]; rfl

def nextRow (t : ZMod T) (h : Electric) (V : Row (Sites n)) :=
  if t = 0 then seam n h V else V

omit [NeZero T] in
theorem slice_next (m : Magnetic) (t : ZMod T) (h : Electric) (V : Row (Sites n)) :
    slice f n m (nextRow n t h V) = slice f n m V := by
  unfold nextRow; split
  · exact slice_seam _ _ _ _ _
  · rfl

variable (w : Label) (m : Magnetic) (h : Electric)
    (ht : ∀ i, w (planeEquiv 3 (.inl i)) = h i)
    (hs : ∀ p, w (planeEquiv 3 (.inr p)) = m p)

include ht hs in
theorem energy_split (U : ZMod T → Row (Sites n)) (g : ZMod T → Times (Sites n)) :
    energy f (frame (basis n) T) (signsAt n T w) (assemble U g) =
      (∑ t, across f n (U t) (nextRow n t h (U (t+1))) (g t)) +
       ∑ t, slice f n m (U t) := by
  unfold energy
  rw [← Equiv.sum_comp (planeEquiv 3), Fintype.sum_sum_type]
  have h₀ (i : Fin 3) (t : ZMod T) (x : Sites n) :
      signsAt n T w (planeEquiv 3 (.inl i)) (t,x) =
        if t = 0 ∧ x i = 0 then h i else 0 := by
    unfold signsAt stack
    rw [ht]
    rfl
  simp only [Fintype.sum_prod_type,h₀]
  have h₁ (p : Plane 3) (t : ZMod T) (x : Sites n) :
      signsAt n T w (planeEquiv 3 (.inr p)) (t,x) =
        if x p.1.1 = 0 ∧ x p.1.2 = 0 then m p else 0 := by
    unfold signsAt stack
    rw [hs]
    rfl
  simp only [h₁]
  have hp (i : Fin 3) : planeEquiv 3 (.inl i) = ⟨(0,i.succ), by simp⟩ := rfl
  have hq (p : Plane 3) : planeEquiv 3 (.inr p) =
      ⟨(p.1.1.succ,p.1.2.succ), by simpa using p.2⟩ := rfl
  simp only [hp,hq,face,CenteredWords.read,delta,Bool.false_eq_true,ite_false,
    frame,Fin.cases_zero,Fin.cases_succ,assemble,Prod.fst_add,Prod.snd_add,add_zero]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun t _ => sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
    by_cases hz : t = 0
    · simp only [nextRow,hz,ite_true,seam,eq_self,true_and]
      rw [← mul_assoc (g 0 x), ← central_mul _ (g 0 x)]
      simp only [mul_assoc]
    · simp [nextRow,hz]
  · exact sum_comm

include ht hs in
theorem weight_split (U : ZMod T → Row (Sites n)) (g : ZMod T → Times (Sites n)) :
    weight f (frame (basis n) T) (signsAt n T w) (assemble U g) =
      ∏ t, edge f n m (U t) (nextRow n t h (U (t+1))) (g t) := by
  change Real.exp (-energy _ _ _ _) = _
  rw [energy_split f n w m h ht hs]
  simp only [edge,slice_next,← Real.exp_sum,sum_neg_distrib,sum_add_distrib,← sum_div]
  have hu : ∑ t, slice f n m (U (t+1)) = ∑ t, slice f n m (U t) :=
    Equiv.sum_comp (Equiv.addRight 1) (fun t => slice f n m (U t))
  rw [hu]
  refine congrArg Real.exp ?_
  ring

include ht hs in
theorem integral_product :
    partition f (shape T n) w =
      ∫ U : ZMod T → Row (Sites n), ∏ t, kernel f n m (U t,nextRow n t h (U (t+1))) := by
  rw [time_first,← split_preserving.integral_comp']
  simp_rw [split_apply,weight_split f n w m h ht hs]
  have hc : Continuous (fun p : (ZMod T → Row (Sites n)) × (ZMod T → Times (Sites n)) =>
      ∏ t, edge f n m (p.1 t) (nextRow n t h (p.1 (t+1))) (p.2 t)) := by
    apply continuous_finsetProd
    intro t _
    unfold nextRow
    split <;> simp only [edge,slice,across,seam] <;> fun_prop
  rw [integral_prod _ (IntegralKernel.integrable_continuous_fun _ hc)]
  apply integral_congr_ae
  filter_upwards with U
  exact integral_fintype_prod_eq_prod (fun t => edge f n m (U t) (nextRow n t h (U (t+1))))

theorem single (U : ZMod T → Row (Sites n)) :
    ∏ t, kernel f n m (U t,nextRow n t h (U (t+1))) =
      (kernel f n m (U 0,(signs n).act h (U 1)) / kernel f n m (U 0,U 1)) *
        ∏ t, kernel f n m (U t,U (t+1)) := by
  rw [← mul_prod_erase _ _ (mem_univ 0), ← mul_prod_erase _ (fun t =>
    kernel f n m (U t,U (t+1))) (mem_univ 0), ← mul_assoc,zero_add,
    div_mul_cancel₀ _ (kernel_pos f n m _).ne']
  refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun t ht => ?_)
  · simp [nextRow,signs]
  · have hn := (mem_erase.mp ht).1
    simp only [nextRow,hn,ite_false]

include ht hs in
theorem trace (k : ℕ) (hk : T = 2*(k+1)) :
    partition f (shape T n) w = (signs n).twisted (kernel f n m) k h := by
  rw [integral_product f n w m h ht hs]
  simp_rw [single]
  rw [volume_pi]
  exact (signs n).cycle h (symmetric f n m) (commutes f n m) (kernel_pos f n m) k hk

def boxes : TwistDichotomy.Boxes := fun x => partition f (mesh x)

/-- Every even rectangle and every choice of time use actual Haar integrals. -/
theorem system : TwistDichotomy.System (boxes f) := by
  refine ⟨fun x => positive f _ _, ?_⟩
  intro i x m
  let r := Equiv.swap 0 i
  let u (j : Fin 3) := mesh x (r j.succ)
  refine TransferSectors.Sector.of_kernel (signs u) (fun p => (kernel_pos f u m p).le)
    (symmetric f u m) (commutes f u m) (x i).2 _ ?_
  intro q h
  let y := TwistDichotomy.stretch i x q
  have hr : ∀ j, shape (mesh y i) u j = mesh y (r j) := by
    intro j
    cases j using Fin.cases with
    | zero => simp [r,shape]
    | succ j =>
      have hn : r j.succ ≠ i := by
        rw [← show r 0 = i by simp [r], Ne, r.injective.eq_iff]
        exact Fin.succ_ne_zero _
      change mesh x (r j.succ) = _
      simp [mesh,y,TwistDichotomy.stretch]
      exact (Function.update_of_ne hn _ _).symm
  change partition f (mesh y) _ = _
  rw [← rotate f _ _ r hr]
  refine trace f u _ m h (TwistPlanes.temporal i m h) (TwistPlanes.spatial i m h) _ ?_
  simp [mesh,y,TwistDichotomy.stretch]
  exact congrArg (fun v : ℕ+ => (v : ℕ)) (Function.update_self i
    (⟨(x i : ℕ)*q-1+1,Nat.succ_pos _⟩ : ℕ+) x)

open TwistDichotomy (periodic projected)

theorem ordinary (β : ℝ) :
    periodic (boxes (linear β)) = fun x => SU2RectangularTrace.Z β (mesh x) :=
  funext fun _ => wilson_partition _ _

/-- At every coupling at least one of the two tests has a large defect. -/
theorem incompatible (β : ℝ) (x : Size) :
    8 * Real.log (24/11) ≤ max
      (TwistDichotomy.delta (fun y => SU2RectangularTrace.Z β (mesh y)) x)
      (TwistDichotomy.delta (projected (boxes (linear β))) x) := by
  rw [← ordinary]
  exact (system _).incompatible _

theorem loss (β : ℝ) (x : Size) (w : Label) :
    1 - partition (linear β) (mesh x) w / SU2RectangularTrace.Z β (mesh x) ≤
      4 * TwistDichotomy.delta (fun y => SU2RectangularTrace.Z β (mesh y)) x := by
  have he := (system (linear β)).lift x w
  rw [ordinary] at he
  simpa only [boxes,wilson_partition] using he

end Mettapedia.QuantumTheory.YangMills.SU2TwistTrace
