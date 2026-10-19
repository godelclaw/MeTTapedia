import Mettapedia.QuantumTheory.YangMills.MaxwellAveragedGap

/-!
# Soft errors in a finite averaged Maxwell history

The complete-cell block contracts counting-sum link mass by one quarter.
Consequently the errors introduced at different scales have a summable
effect on final curvature. Common-endpoint gradients are retained explicitly.
These are quadratic estimates; no nonlinear Wilson comparison is asserted.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Finset
open scoped Classical
namespace Mettapedia.QuantumTheory.YangMills.MaxwellAveragedSoft
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open MaxwellAveragedBlock
open MaxwellAveragedGap (mass mass_nonneg)

lemma square_sum_add_le {ι : Type*} [Fintype ι] (A B : ι → ℝ)
    {a b x y : ℝ} (ha : 0≤a) (hb : 0≤b) (hx : 0≤x) (hy : 0≤y)
    (hA : (∑ i,A i^2)≤a*x) (hB : (∑ i,B i^2)≤b*y) :
    (∑ i,(A i+B i)^2)≤(a+b)*(x+y) := by
  let c := ∑ i,A i*B i
  have hc : c^2≤(a*x)*(b*y) :=
    (sum_mul_sq_le_sq_mul_sq univ A B).trans
      (mul_le_mul hA hB (sum_nonneg (fun _ _ => sq_nonneg _)) (mul_nonneg ha hx))
  have hcross : 2*c≤a*y+b*x := by
    have hp : 0≤a*y+b*x := add_nonneg (mul_nonneg ha hy) (mul_nonneg hb hx)
    by_cases h : c≤0
    · linarith
    · nlinarith [sq_nonneg (a*y-b*x)]
  have he : (∑ i,(A i+B i)^2)=(∑ i,A i^2)+(∑ i,B i^2)+2*c := by
    simp_rw [show ∀ i,(A i+B i)^2=A i^2+B i^2+2*(A i*B i) by intro i;ring]
    rw [sum_add_distrib,sum_add_distrib,← mul_sum]
  rw [he]
  nlinarith

lemma sum_shift_sq {n : ℕ} (A : Link 4 n → ℝ) (μ : Fin 4) (t : Site 4 n) :
    (∑ x : Site 4 n,A (x+t,μ)^2)=∑ x,A (x,μ)^2 :=
  Equiv.sum_comp (Equiv.addRight t) (fun x => A (x,μ)^2)

/-- A direct counting estimate, valid on every torus, including odd sides. -/
theorem energy_le_mass {n : ℕ} (A : Link 4 n → ℝ) : energy A≤24*mass A := by
  have hplane (μ ν : Fin 4) :
      (∑ x : Site 4 n,curlAt A x μ ν^2)≤
        8*((∑ x : Site 4 n,A (x,μ)^2)+(∑ x : Site 4 n,A (x,ν)^2)) := by
    have hp (x : Site 4 n) : curlAt A x μ ν^2≤
        4*(A (x,μ)^2+A (x+step μ,ν)^2+A (x+step ν,μ)^2+A (x,ν)^2) := by
      dsimp only [curlAt]
      nlinarith [sq_nonneg (A (x,μ)-A (x+step μ,ν)),
        sq_nonneg (A (x,μ)+A (x+step ν,μ)),sq_nonneg (A (x,μ)+A (x,ν)),
        sq_nonneg (A (x+step μ,ν)+A (x+step ν,μ)),
        sq_nonneg (A (x+step μ,ν)+A (x,ν)),sq_nonneg (A (x+step ν,μ)-A (x,ν))]
    have hs := sum_le_sum (fun x (_ : x∈(univ : Finset (Site 4 n))) => hp x)
    simp only [← mul_sum,sum_add_distrib,sum_shift_sq] at hs
    linarith
  change (∑ p : Site 4 n × Plane 4,curlAt A p.1 p.2.1.1 p.2.1.2^2)≤_
  rw [Fintype.sum_prod_type,sum_comm]
  calc
    _ ≤ ∑ p : Plane 4,8*((∑ x : Site 4 n,A (x,p.1.1)^2)+(∑ x,A (x,p.1.2)^2)) :=
      sum_le_sum (fun p _ => hplane p.1.1 p.1.2)
    _ = 24*mass A := by
      rw [PathBlock.sum_plane_four]
      unfold mass
      rw [Fintype.sum_prod_type,sum_comm]
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,Fin.reduceSucc]
      ring

lemma mass_iterate_le (n : ℕ) : ∀ j (A : Link 4 (scaleIndex n j) → ℝ),
    mass (iterate n j A)≤(1/4:ℝ)^j*mass A := by
  intro j
  induction j with
  | zero => intro A; simp only [iterate,pow_zero,one_mul]; exact le_rfl
  | succ j ih =>
    intro A
    change mass (iterate n j (MaxwellAveragedBlock.block A))≤_
    calc
      _ ≤ (1/4:ℝ)^j*mass (MaxwellAveragedBlock.block A) := ih _
      _ ≤ (1/4:ℝ)^j*((1/4:ℝ)*mass A) :=
        mul_le_mul_of_nonneg_left (MaxwellAveragedGap.mass_block_le A) (by positivity)
      _ = _ := by rw [pow_succ];ring

lemma iterate_add (n : ℕ) : ∀ j (A B : Link 4 (scaleIndex n j) → ℝ),
    iterate n j (A+B)=iterate n j A+iterate n j B := by
  intro j
  induction j with
  | zero => intro A B;rfl
  | succ j ih =>
    intro A B
    change iterate n j (MaxwellAveragedBlock.block (A+B))=_
    rw [MaxwellAveragedAnchors.block_add,ih]
    rfl

def History (n : ℕ) : ℕ → Type
  | 0 => Link 4 n → ℝ
  | j+1 => (Link 4 (scaleIndex n (j+1)) → ℝ) × History n j

def finest (n : ℕ) : (j : ℕ) → History n j → Link 4 (scaleIndex n j) → ℝ
  | 0,A => A
  | _+1,h => h.1

def coarse (n : ℕ) : (j : ℕ) → History n j → Link 4 n → ℝ
  | 0,A => A
  | j+1,h => coarse n j h.2

def mismatch (Q : ∀ n,(Link 4 (doubleIndex n) → ℝ) → Link 4 n → ℝ)
    (n j : ℕ) (h : History n (j+1)) : Link 4 (scaleIndex n j) → ℝ :=
  finest n j h.2-Q (scaleIndex n j) h.1

def penalty (Q : ∀ n,(Link 4 (doubleIndex n) → ℝ) → Link 4 n → ℝ)
    (n : ℕ) : (j : ℕ) → History n j → ℝ
  | 0,_ => 0
  | j+1,h => penalty Q n j h.2+mass (mismatch Q n j h)

def propagatedError (Q : ∀ n,(Link 4 (doubleIndex n) → ℝ) → Link 4 n → ℝ)
    (n : ℕ) : (j : ℕ) → History n j → Link 4 n → ℝ
  | 0,_ => 0
  | j+1,h => propagatedError Q n j h.2+iterate n j (mismatch Q n j h)

def geometricWeight : ℕ → ℝ
  | 0 => 0
  | j+1 => geometricWeight j+(1/4:ℝ)^j

lemma geometricWeight_nonneg (j : ℕ) : 0≤geometricWeight j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact add_nonneg ih (by positivity)

lemma geometricWeight_eq (j : ℕ) : geometricWeight j=(4/3:ℝ)*(1-(1/4:ℝ)^j) := by
  induction j with
  | zero => norm_num [geometricWeight]
  | succ j ih => rw [geometricWeight,ih,pow_succ];ring

lemma geometricWeight_le (j : ℕ) : geometricWeight j≤4/3 := by
  rw [geometricWeight_eq]
  nlinarith [show (0:ℝ)≤(1/4:ℝ)^j by positivity]

lemma penalty_nonneg (Q : ∀ n,(Link 4 (doubleIndex n) → ℝ) → Link 4 n → ℝ)
    (n : ℕ) : ∀ j (h : History n j),0≤penalty Q n j h := by
  intro j
  induction j with
  | zero => intro h;exact le_rfl
  | succ j ih => intro h;exact add_nonneg (ih _) (mass_nonneg _)

/-- Quadratic mismatch mass accumulates with a geometric, not a depth factor. -/
theorem mass_propagatedError_le (Q : ∀ n,(Link 4 (doubleIndex n) → ℝ) → Link 4 n → ℝ)
    (n : ℕ) : ∀ j (h : History n j),
      mass (propagatedError Q n j h)≤geometricWeight j*penalty Q n j h := by
  intro j
  induction j with
  | zero => intro h;simp only [propagatedError,mass,Pi.zero_apply,zero_pow (by decide : 2≠0),sum_const_zero,penalty,mul_zero];exact le_rfl
  | succ j ih =>
    intro h
    exact square_sum_add_le _ _ (geometricWeight_nonneg j) (by positivity)
      (penalty_nonneg Q n j h.2) (mass_nonneg _) (ih _) (mass_iterate_le n j _)

/-- Connectors contribute an explicit final gradient and no hidden curvature. -/
theorem coarse_eq (Q : ∀ n,(Link 4 (doubleIndex n) → ℝ) → Link 4 n → ℝ)
    (hQ : ∀ n A,∃ φ : Site 4 n → ℝ,Q n A=MaxwellAveragedBlock.block A+gradient φ)
    (n : ℕ) : ∀ j (h : History n j),∃ φ : Site 4 n → ℝ,
      coarse n j h=iterate n j (finest n j h)+propagatedError Q n j h+gradient φ := by
  intro j
  induction j with
  | zero =>
    intro h
    refine ⟨0,?_⟩
    have hg : gradient (0 : Site 4 n → ℝ)=0 := by ext l;simp [gradient]
    simp only [coarse,finest,iterate,propagatedError,hg,add_zero]
  | succ j ih =>
    intro h
    obtain ⟨φ,hφ⟩ := ih h.2
    obtain ⟨ψ,hψ⟩ := hQ (scaleIndex n j) h.1
    refine ⟨φ+iterateSite n j ψ,?_⟩
    have he : finest n j h.2=MaxwellAveragedBlock.block h.1+mismatch Q n j h+gradient ψ := by
      rw [mismatch,hψ]
      abel
    change coarse n j h.2=iterate n j (MaxwellAveragedBlock.block h.1)+
      (propagatedError Q n j h.2+iterate n j (mismatch Q n j h))+gradient _
    rw [hφ,he,MaxwellAveragedAnchors.iterate_add_gradient,iterate_add,
      MaxwellAveragedAnchors.gradient_add]
    abel

lemma energy_add_le {n : ℕ} (A B : Link 4 n → ℝ)
    {a b x y : ℝ} (ha : 0≤a) (hb : 0≤b) (hx : 0≤x) (hy : 0≤y)
    (hA : energy A≤a*x) (hB : energy B≤b*y) :
    energy (A+B)≤(a+b)*(x+y) := by
  have he (p : Plaquette 4 n) : curl (A+B) p=curl A p+curl B p := by
    simp only [curl,curlAt,Pi.add_apply]
    ring
  simp only [energy,he]
  exact square_sum_add_le _ _ ha hb hx hy hA hB

def softRate (α : ℝ) : ℝ := α/(α+32)

lemma softRate_pos {α : ℝ} (hα : 0<α) : 0<softRate α := div_pos hα (by positivity)

/-- Every soft mismatch is retained; the coefficient is independent of depth
and volume. Only the block's coarse-gradient identity is required. -/
theorem uniform_history_coercivity
    (Q : ∀ n,(Link 4 (doubleIndex n) → ℝ) → Link 4 n → ℝ)
    (hQ : ∀ n A,∃ φ : Site 4 n → ℝ,Q n A=MaxwellAveragedBlock.block A+gradient φ)
    {α : ℝ} (hα : 0<α) (n j : ℕ) (h : History n j) :
    softRate α*energy (coarse n j h)≤energy (finest n j h)+α*penalty Q n j h := by
  obtain ⟨φ,hφ⟩ := coarse_eq Q hQ n j h
  have hP := penalty_nonneg Q n j h
  have herror : energy (propagatedError Q n j h)≤32*penalty Q n j h := by
    have hm := mass_propagatedError_le Q n j h
    have hw := mul_le_mul_of_nonneg_right (geometricWeight_le j) hP
    have hc := energy_le_mass (propagatedError Q n j h)
    nlinarith
  have hnoise : energy (propagatedError Q n j h)≤(32/α)*(α*penalty Q n j h) := by
    convert herror using 1
    field_simp
  have htotal := energy_add_le (iterate n j (finest n j h)) (propagatedError Q n j h)
    (a := 1) (b := 32/α) (x := energy (finest n j h)) (y := α*penalty Q n j h)
    (by norm_num) (div_nonneg (by norm_num) hα.le) (energy_nonneg _) (mul_nonneg hα.le hP)
    (by simpa only [one_mul] using energy_iterate_le n j (finest n j h)) hnoise
  have he : energy (coarse n j h)≤(1+32/α)*(energy (finest n j h)+α*penalty Q n j h) := by
    rw [hφ,energy_add_gradient]
    exact htotal
  have hi := mul_le_mul_of_nonneg_left he (softRate_pos hα).le
  have hc : softRate α*(1+32/α)=1 := by
    unfold softRate
    field_simp
  simpa only [← mul_assoc,hc,one_mul] using hi

/-- The actual common-endpoint derivative satisfies the required gauge-class
identity; its gauge potential is not silently replaced by a cell average. -/
lemma actual_block_mod_gradient (n : ℕ) (A : Link 4 (doubleIndex n) → ℝ) :
    ∃ φ : Site 4 n → ℝ,
      MaxwellAveragedGap.block A=MaxwellAveragedBlock.block A+gradient φ := by
  refine ⟨siteAverage (-gaugePotential A),?_⟩
  have hr : MaxwellAveragedGap.rooted A=A+gradient (-gaugePotential A) := by
    ext l
    simp only [MaxwellAveragedGap.rooted,Pi.sub_apply,Pi.add_apply,gradient,Pi.neg_apply]
    ring
  rw [MaxwellAveragedGap.block,hr,MaxwellAveragedAnchors.block_add,block_gradient]

/-- Actual anchored-path Maxwell histories retain a positive rate at every
finite depth, despite the noise at all intermediate scales. -/
theorem actual_uniform_history_coercivity {α : ℝ} (hα : 0<α) (n j : ℕ) (h : History n j) :
    softRate α*energy (coarse n j h)≤energy (finest n j h)+
      α*penalty (fun _ A => MaxwellAveragedGap.block A) n j h :=
  uniform_history_coercivity _ actual_block_mod_gradient hα n j h

/-- The same rate applies simultaneously to the three linearized colors. -/
theorem actual_color_history_coercivity {α : ℝ} (hα : 0<α) (n j : ℕ)
    (h : Fin 3 → History n j) :
    softRate α*(∑ c,energy (coarse n j (h c)))≤
      (∑ c,energy (finest n j (h c)))+
        α*∑ c,penalty (fun _ A => MaxwellAveragedGap.block A) n j (h c) := by
  have hs := sum_le_sum (fun c (_ : c∈(univ : Finset (Fin 3))) => actual_uniform_history_coercivity hα n j (h c))
  simpa only [sum_add_distrib,← mul_sum] using hs

lemma softRate_choice : softRate (64/3)=2/5 := by norm_num [softRate]

end Mettapedia.QuantumTheory.YangMills.MaxwellAveragedSoft
