import Mettapedia.QuantumTheory.YangMills.BinaryIntersection
import Mettapedia.QuantumTheory.YangMills.SU2TwistTrace

/-!
# Binary plaquette sums as even traces

The product of uniform link measures induces a uniform distribution
on the distinct curls. Split it before imposing the six twists. The
time-independent kernel is symmetric and strictly positive at every
positive activity, including the self-dual activity.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.BinaryTorus

open BinaryFlux (Bits twice wt mass)
open TwistPlanes (Bit Label Electric Magnetic)
open CenteredConnectors SU2CenteredBlock
open StrongCouplingCrossing (Plane)
open StrongCouplingTransferGap.WilsonFinite (uniformReference planeEquiv)
open CompactTransferGap
open SU2PurityTest (mesh Size)
open SU2RectangularTrace (frame shape basis join_respects)
open SU2TwistTrace (Sites)

variable {G H : Type} [Fintype G] [Fintype H]

def avg (f : G → ℝ) := (Fintype.card G : ℝ)⁻¹ * ∑ x, f x

theorem avg_equiv (r : G ≃ H) {f : G → ℝ} {g : H → ℝ} (h : ∀ x, f x = g (r x)) :
    avg f = avg g := by rw [avg,avg,Fintype.card_congr r,Fintype.sum_equiv r _ _ h]

theorem avg_product (f : G × H → ℝ) : avg f = avg (fun g => avg (fun h => f (g,h))) := by
  simp only [avg,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,← mul_sum]
  ring

theorem avg_pi [DecidableEq G] (f : G → H → ℝ) :
    avg (fun x : G → H => ∏ i, f i (x i)) = ∏ i, avg (f i) := by
  simp only [avg,Fintype.card_fun,Nat.cast_pow,← Fintype.prod_sum,prod_mul_distrib,
    prod_const,card_univ,inv_pow]

theorem avg_pos [Nonempty G] {f : G → ℝ} (h : ∀ g, 0 < f g) : 0 < avg f :=
  mul_pos (by positivity) (sum_pos (fun g _ => h g) univ_nonempty)

theorem avg_hom [AddCommGroup G] [AddCommGroup H] (d : G →+ H)
    (hd : Function.Surjective d) (f : H → ℝ) : avg (f ∘ d) = avg f := by
  have hh (y : H) : ∑ x, f (y + d x) = ∑ x, f (d x) := by
    obtain ⟨x,rfl⟩ := hd y
    simpa only [Equiv.coe_addLeft,map_add] using
      Equiv.sum_comp (Equiv.addLeft x) (fun u => f (d u))
  have he (x : G) : ∑ y, f (y + d x) = ∑ y, f y := Equiv.sum_comp (Equiv.addRight _) f
  have ht := sum_comm (s := univ) (t := univ) (f := fun y x => f (y + d x))
  simp only [he,hh,sum_const,card_univ,nsmul_eq_mul] at ht
  simp only [avg,Function.comp_apply,← div_eq_inv_mul]
  rw [div_eq_div_iff (by positivity) (by positivity),mul_comm,mul_comm _ (Fintype.card G:ℝ)]
  exact ht

private theorem uniform_probability (E : Type*) [MeasurableSpace E] [Fintype E] [Nonempty E]
    [MeasurableSingletonClass E] : IsProbabilityMeasure (uniformReference E) := by
  constructor
  classical
  rw [uniformReference, Measure.uniformOfFinset_apply]
  simp [ENNReal.div_self, Fintype.card_ne_zero]

theorem product_uniform [MeasurableSpace H] [MeasurableSingletonClass H] [Nonempty H]
    [DecidableEq G] (f : (G → H) → ℝ) :
    (∫ x, f x ∂Measure.pi (fun _ => uniformReference H)) = avg f := by
  letI : IsProbabilityMeasure (uniformReference H) := uniform_probability H
  rw [integral_fintype (.of_finite)]
  simp only [Measure.real, Measure.pi_singleton]
  simp only [uniformReference, Measure.uniformOfFinset_apply_singleton_of_mem (mem_univ _),
    prod_const, card_univ, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, ← mul_sum,avg,Fintype.card_fun,Nat.cast_pow,inv_pow]

local instance : TopologicalSpace Bit := ⊥
local instance : DiscreteTopology Bit := ⟨rfl⟩
local instance : BorelSpace Bit := ⟨by rw [borel_eq_top_of_discrete]; rfl⟩

theorem uniform_mp [MeasurableSpace H] [MeasurableSingletonClass H] [Nonempty H]
    (r : Equiv.Perm H) :
    MeasurePreserving r (uniformReference H) (uniformReference H) := by
  have hm : Measurable r := measurable_of_finite _
  refine ⟨hm,Measure.ext_of_singleton fun x => ?_⟩
  rw [Measure.map_apply hm (measurableSet_singleton _)]
  have he : r ⁻¹' ({x} : Set H) = {r.symm x} := by ext; simp [Equiv.eq_symm_apply]
  simp only [he, uniformReference, Measure.uniformOfFinset_apply_singleton_of_mem (mem_univ _)]

variable (u : ℝ)

def Z (n : Axis → ℕ) [∀ i, NeZero (n i)] (w : Label) :=
  (Fintype.card (Image n) : ℝ)⁻¹ * B n u w

variable {X Y : Type} [AddCommGroup X] [Fintype X] [DecidableEq X]
    [AddCommGroup Y] [Fintype Y] [DecidableEq Y]

def sites (e : Axis → X) (σ : Plaquettes X) :=
  avg fun U : Bonds X => mass u (σ + boundary e U)

theorem Z_eq (n : Axis → ℕ) [∀ i, NeZero (n i)] (w : Label) :
    Z u n w = sites u (unit n) (stack n w) :=
  (avg_hom (boundary (unit n)).rangeRestrict (AddMonoidHom.rangeRestrict_surjective _)
    (fun s => mass u (stack n w + includeImage n s))).symm

theorem sites_equiv {e : Axis → X} {g : Axis → Y} {r : Equiv.Perm Axis} {S : X ≃ Y}
    (ht : ∀ x i, S (x+e i) = S x + g (r i)) {σ : Plaquettes X} {τ : Plaquettes Y}
    (he : ∀ p x, σ (p,x) = τ (TwistPlanes.perm r p,S x)) :
    sites u e σ = sites u g τ := by
  symm
  let L : Bonds Y ≃ Bonds X := (S.prodCongr r).symm.arrowCongr (Equiv.refl _)
  refine avg_equiv L fun U => Eq.symm ?_
  refine Fintype.prod_equiv ((TwistPlanes.perm r).prodCongr S) _ _ ?_
  rintro ⟨p,x⟩
  change wt u (σ (p,x) + curl e (L U) x p.1.1 p.1.2) =
    wt u (τ (TwistPlanes.perm r p,S x) +
      curl g U (S x) (TwistPlanes.perm r p).1.1 (TwistPlanes.perm r p).1.2)
  have hl (x i) : L U (x,i) = U (S x,r i) := rfl
  rw [he]
  congr 2
  rcases SU2TwistTrace.sorted r p with hx | hx <;>
    simp only [curl,hx,hl,ht]
  abel

theorem Z_rotate (n m : Axis → ℕ) [∀ i, NeZero (n i)] [∀ i, NeZero (m i)]
    (r : Equiv.Perm Axis) (hr : ∀ i, n i = m (r i)) (w : Label) :
    Z u n (w ∘ TwistPlanes.perm r) = Z u m w := by
  rw [Z_eq,Z_eq]
  let S := motion ⟨r,fun _ => false⟩ hr 0
  have hu (x i) : S (x+unit n i) = S x + unit m (r i) :=
    motion_respects ⟨r,fun _ => false⟩ hr 0 x (i,false)
  refine sites_equiv u (S := S) (r := r) hu ?_
  intro p x
  have hz (i : Axis) : S x (r i) = 0 ↔ x i = 0 := by
    have hc {a b : ℕ} (h : a = b) (t : ZMod a) :
        orient h false t = 0 ↔ t = 0 := by subst b; rfl
    have hv := motion_apply ⟨r,fun _ => false⟩ hr 0 x i
    rw [Pi.zero_apply,add_zero] at hv
    exact hv.symm ▸ (hc (hr i) (x i))
  simp only [stack_apply,Function.comp_apply]
  apply if_congr _ rfl rfl
  unfold located
  rcases SU2TwistTrace.sorted r p with hx | hx <;> rw [hx] <;> simp only [hz,and_comm]

variable (n : Fin 3 → ℕ) [∀ i, NeZero (n i)]

abbrev Row := Bits (Sites n × Fin 3)
abbrev Time := Bits (Sites n)

def seam (h : Electric) : Row n := fun l => if l.1 l.2 = 0 then h l.2 else 0

def action : IntegralKernel.SignAction Electric (Row n) (uniformReference _) where
  act h := (seam n h + ·)
  zero x := by have hz : seam n 0 = 0 := by ext; simp [seam]
               rw [hz,zero_add]
  add g h x := by
    have hu : seam n (g+h) = seam n g + seam n h := by
      funext l
      simp only [seam,Pi.add_apply]
      split <;> simp
    rw [hu,add_assoc]
  twice := BinaryFlux.dup
  cont _ := continuous_of_discreteTopology
  mp g := uniform_mp (Equiv.addLeft (seam n g))

def slice (m : Magnetic) (U : Row n) :=
  ∏ p : Plane 3, ∏ x : Sites n,
    wt u ((if x p.1.1 = 0 ∧ x p.1.2 = 0 then m p else 0) +
      (U (x,p.1.1) + U (x+basis n p.1.1,p.1.2) + U (x+basis n p.1.2,p.1.1) + U (x,p.1.2)))

theorem slice_seam (m : Magnetic) (h : Electric) (U : Row n) :
    slice u n m (seam n h + U) = slice u n m U := by
  refine prod_congr rfl fun p _ => prod_congr rfl fun x _ => ?_
  have hne := ne_of_lt p.2
  have he (a b x y z w : Bit) : a+x+(b+y)+(a+z)+(b+w) = x+y+z+w := by
    rw [show a+x+(b+y)+(a+z)+(b+w) = a+a+(b+b)+(x+y+z+w) by abel,
      twice,twice,zero_add,zero_add]
  simp only [seam,Pi.add_apply,basis,hne,Ne.symm hne,ite_false,add_zero,he]

def across (U V : Row n) (g : Time n) :=
  ∏ i, ∏ x, wt u (g x + V (x,i) + g (x+basis n i) + U (x,i))

def edge (m : Magnetic) (U V : Row n) (g : Time n) :=
  Real.sqrt (slice u n m U) * Real.sqrt (slice u n m V) * across u n U V g

def kernel (m : Magnetic) : C(Row n × Row n,ℝ) :=
  ⟨fun p => avg (edge u n m p.1 p.2),continuous_of_discreteTopology⟩

theorem wt_pos (hu : 0 < u) (b : Bit) : 0 < wt u b := by unfold wt; split <;> positivity

theorem slice_pos (hu : 0 < u) (m : Magnetic) (U : Row n) :
    0 < slice u n m U := prod_pos fun _ _ => prod_pos fun _ _ => wt_pos u hu _

theorem kernel_pos (hu : 0 < u) (m : Magnetic) (p : Row n × Row n) :
    0 < kernel u n m p :=
  avg_pos fun _ => mul_pos (mul_pos (Real.sqrt_pos.mpr (slice_pos u n hu _ _))
    (Real.sqrt_pos.mpr (slice_pos u n hu _ _))) (prod_pos fun _ _ => prod_pos fun _ _ =>
      wt_pos u hu _)

theorem symmetric (m : Magnetic) (U V : Row n) :
    kernel u n m (U,V) = kernel u n m (V,U) := by
  have he (g) : across u n U V g = across u n V U g := by
    refine prod_congr rfl fun i _ => prod_congr rfl fun x _ => congrArg (wt u) ?_
    abel
  change avg (edge u n m U V) = avg (edge u n m V U)
  apply congrArg avg
  funext g
  rw [edge,edge,he,mul_comm (Real.sqrt _)]

theorem commutes (m : Magnetic) : (action n).Commutes (kernel u n m) := by
  intro h U V
  have he (g) : across u n (seam n h + U) V g = across u n U (seam n h + V) g := by
    refine prod_congr rfl fun i _ => prod_congr rfl fun x _ => congrArg (wt u) ?_
    simp only [Pi.add_apply]
    abel
  change avg (edge u n m (seam n h + U) V) = avg (edge u n m U (seam n h + V))
  apply congrArg avg
  funext g
  rw [edge,edge,slice_seam,slice_seam,he]


variable {T : ℕ} [NeZero T]

def assemble (U : ZMod T → Row n) (g : ZMod T → Time n) : Bonds (ZMod T × Sites n) :=
  fun l => Fin.cases (g l.1.1 l.1.2) (fun i => U l.1.1 (l.1.2,i)) l.2

def slices (T : ℕ) :
    (ZMod T → Row n) × (ZMod T → Time n) ≃ Bonds (ZMod T × Sites n) where
  toFun p := assemble n p.1 p.2
  invFun F := (fun t l => F ((t,l.1),l.2.succ), fun t x => F ((t,x),0))
  left_inv p := by
    refine Prod.ext ?_ ?_ <;> funext t l <;> simp [assemble]
  right_inv F := by
    funext l
    rcases l with ⟨⟨t,x⟩,i⟩
    cases i using Fin.cases <;> simp [assemble]

def next (t : ZMod T) (h : Electric) (V : Row n) :=
  if t = 0 then seam n h + V else V

omit [NeZero T] in
theorem slice_next (m : Magnetic) (t : ZMod T) (h : Electric) (V : Row n) :
    slice u n m (next n t h V) = slice u n m V := by
  unfold next; split
  · exact slice_seam _ _ _ _ _
  · rfl

variable (w : Label) (m : Magnetic) (h : Electric)
    (ht : ∀ i, w (planeEquiv 3 (.inl i)) = h i)
    (hs : ∀ p, w (planeEquiv 3 (.inr p)) = m p)

def signsAt (T : ℕ) : Plaquettes (ZMod T × Sites n) :=
  fun px => stack (shape T n) w (px.1,SU2RectangularTrace.join T n px.2)

theorem first :
    Z u (shape T n) w = sites u (frame (basis n) T) (signsAt n w T) := by
  rw [Z_eq]
  symm
  have he (x i) : SU2RectangularTrace.join T n (x+frame (basis n) T i) =
      SU2RectangularTrace.join T n x + unit (shape T n) i :=
    join_respects n x (i,false)
  refine sites_equiv u (S := SU2RectangularTrace.join T n) (r := Equiv.refl _) he ?_
  intro p x
  have hc : TwistPlanes.perm (Equiv.refl _) p = p := by
    simp [TwistPlanes.perm,WilsonReflectionPositivity.Lattice.Frame.planeEquiv,
      WilsonReflectionPositivity.Lattice.Frame.planeMap,p.2]
  rw [hc]; rfl

include ht hs in
theorem split (U : ZMod T → Row n) (g : ZMod T → Time n) :
    mass u (signsAt n w T + boundary (frame (basis n) T) (assemble n U g)) =
      (∏ t, across u n (U t) (next n t h (U (t+1))) (g t)) *
       ∏ t, slice u n m (U t) := by
  rw [mass,Fintype.prod_prod_type,← Equiv.prod_comp (planeEquiv 3),Fintype.prod_sum_type]
  have h₀ (i : Fin 3) (t : ZMod T) (x : Sites n) :
      signsAt n w T (planeEquiv 3 (.inl i),t,x) =
        if t = 0 ∧ x i = 0 then h i else 0 := by
    unfold signsAt
    rw [stack_apply,ht]
    apply if_congr _ rfl rfl
    rfl
  have h₁ (p : Plane 3) (t : ZMod T) (x : Sites n) :
      signsAt n w T (planeEquiv 3 (.inr p),t,x) =
        if x p.1.1 = 0 ∧ x p.1.2 = 0 then m p else 0 := by
    unfold signsAt
    rw [stack_apply,hs]
    apply if_congr _ rfl rfl
    rfl
  simp only [Fintype.prod_prod_type,Pi.add_apply,h₀,h₁]
  have hp (i : Fin 3) : planeEquiv 3 (.inl i) = ⟨(0,i.succ), by simp⟩ := rfl
  have hq (p : Plane 3) : planeEquiv 3 (.inr p) =
      ⟨(p.1.1.succ,p.1.2.succ), by simpa using p.2⟩ := rfl
  simp only [hp,hq,boundary,AddMonoidHom.coe_mk,ZeroHom.coe_mk,curl,
    frame,Fin.cases_zero,Fin.cases_succ,assemble,Prod.fst_add,Prod.snd_add,add_zero]
  congr 1
  · rw [prod_comm]
    refine prod_congr rfl fun t _ => prod_congr rfl fun i _ =>
      prod_congr rfl fun x _ => congrArg (wt u) ?_
    by_cases hz : t = 0
    · simp [next,hz,seam]
      abel
    · simp [next,hz]
  · exact prod_comm

include ht hs in
theorem edge_split (hu : 0 < u) (U : ZMod T → Row n) (g : ZMod T → Time n) :
    mass u (signsAt n w T + boundary (frame (basis n) T) (assemble n U g)) =
      ∏ t, edge u n m (U t) (next n t h (U (t+1))) (g t) := by
  rw [split u n w m h ht hs]
  simp only [edge,slice_next,prod_mul_distrib]
  have he : ∏ t, Real.sqrt (slice u n m (U (t+1))) = ∏ t, Real.sqrt (slice u n m (U t)) :=
    Equiv.prod_comp (Equiv.addRight 1) (fun t => Real.sqrt (slice u n m (U t)))
  rw [he,mul_comm]
  refine congrArg₂ (fun x y : ℝ => x * y) ?_ rfl
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun t _ => ?_
  exact (Real.mul_self_sqrt (slice_pos u n hu _ _).le).symm


include ht hs in
theorem product (hu : 0 < u) : Z u (shape T n) w =
    avg (fun U : ZMod T → Row n => ∏ t, kernel u n m (U t,next n t h (U (t+1)))) := by
  rw [first,sites,← avg_equiv (slices n T) (f := fun p =>
    ∏ t, edge u n m (p.1 t) (next n t h (p.1 (t+1))) (p.2 t))
    (fun p => (edge_split u n w m h ht hs hu p.1 p.2).symm),avg_product]
  apply congrArg avg
  funext U
  exact avg_pi (fun t => edge u n m (U t) (next n t h (U (t+1))))

theorem single (hu : 0 < u) (U : ZMod T → Row n) :
    ∏ t, kernel u n m (U t,next n t h (U (t+1))) =
      (kernel u n m (U 0,(action n).act h (U 1)) / kernel u n m (U 0,U 1)) *
        ∏ t, kernel u n m (U t,U (t+1)) := by
  rw [← mul_prod_erase _ _ (mem_univ 0), ← mul_prod_erase _ (fun t =>
    kernel u n m (U t,U (t+1))) (mem_univ 0), ← mul_assoc,zero_add,
    div_mul_cancel₀ _ (kernel_pos u n hu m _).ne']
  refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun t ht => ?_)
  · simp [next,action]
  · have hn := (mem_erase.mp ht).1
    simp only [next,hn,ite_false]

local instance : IsProbabilityMeasure (uniformReference (Row n)) := uniform_probability (Row n)

include ht hs in
theorem trace (hu : 0 < u) (k : ℕ) (hk : T = 2*(k+1)) :
    Z u (shape T n) w = (action n).twisted (kernel u n m) k h := by
  rw [product u n w m h ht hs hu]
  simp_rw [single u n m h hu]
  have he := (action n).cycle h (symmetric u n m) (commutes u n m) (kernel_pos u n hu m) k hk
  rw [product_uniform] at he
  exact he

def boxes : TwistDichotomy.Boxes := fun x => Z u (mesh x)

theorem system (hu : 0 < u) : TwistDichotomy.System (boxes u) := by
  refine ⟨fun x => mul_pos (by positivity) (B_pos (mesh x) hu.le), ?_⟩
  intro i x m
  let r := Equiv.swap 0 i
  let v (j : Fin 3) := mesh x (r j.succ)
  refine TransferSectors.Sector.of_kernel (action v) (fun p => (kernel_pos u v hu m p).le)
    (symmetric u v m) (commutes u v m) (x i).2 _ ?_
  intro q h
  let y := TwistDichotomy.stretch i x q
  have hr : ∀ j, shape (mesh y i) v j = mesh y (r j) := by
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
  change Z u (mesh y) _ = _
  rw [← Z_rotate u _ _ r hr]
  refine trace u v _ m h (TwistPlanes.temporal i m h) (TwistPlanes.spatial i m h) hu _ ?_
  simp [mesh,y,TwistDichotomy.stretch]
  exact congrArg (fun v : ℕ+ => (v : ℕ)) (Function.update_self i
    (⟨(x i : ℕ)*q-1+1,Nat.succ_pos _⟩ : ℕ+) x)

open TwistDichotomy (delta periodic projected)

theorem summed : projected (boxes critical) = periodic (boxes critical) := by
  funext x
  simp only [projected,periodic,boxes,Z,TwistPlanes.gauged,← mul_sum,critical_trace]
  ring

theorem critical_lower (x : Size) :
    8 * Real.log (24/11) ≤ delta (periodic (boxes critical)) x := by
  have hh := (system critical critical_pos).incompatible x
  rw [summed,max_self] at hh
  exact hh

end Mettapedia.QuantumTheory.YangMills.BinaryTorus
