import Mettapedia.QuantumTheory.YangMills.MaxwellAveragedBackground
import Mettapedia.QuantumTheory.YangMills.MaxwellAveragedSoft

/-!
# Soft Maxwell histories in compatible flat unitary backgrounds

Complete-cell averaging contracts squared link mass by one quarter, also
for charged complex fields with unitary phases. The resulting geometric
series pays all parent-child mismatches with coefficient 32. Therefore
alpha/(alpha+32) times the final coarse curvature is bounded by the finest
curvature plus alpha times every mismatch, uniformly in volume, depth and
compatible constant flat holonomy. No intermediate bare action is inserted.

The actual changing-volume Wilson Schur forms are treated in
`SU2WilsonAveragedStiffness`. These are quadratic comparisons; no relative
nonlinear finite-temperature estimate or determinant ordering is asserted.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
noncomputable section
open Finset
open scoped Classical ComplexOrder Matrix
namespace Mettapedia.QuantumTheory.YangMills.MaxwellAveragedBackgroundSoft
open StrongCouplingCrossing WilsonDyadicGeometry MaxwellAveragedBackground
open MaxwellAveragedBlock (Cell cellPoint)
open MaxwellAveragedSoft (geometricWeight geometricWeight_nonneg geometricWeight_le softRate softRate_pos)

def mass {n : ℕ} (A : Link 4 n → ℂ) : ℝ := ∑ l, ‖A l‖^2

lemma mass_nonneg {n : ℕ} (A : Link 4 n → ℂ) : 0≤mass A :=
  sum_nonneg (fun _ _=>sq_nonneg _)

lemma norm_add_sq_le (a b : ℂ) : ‖a+b‖^2≤2*‖a‖^2+2*‖b‖^2 := by
  have h : ‖a+b‖^2≤(‖a‖+‖b‖)^2 := by
    gcongr
    exact norm_add_le _ _
  nlinarith [sq_nonneg (‖a‖-‖b‖)]

lemma block_point_sq_le {n : ℕ} (ζ : Fin 4 → ℂ) (hζ : ∀μ,‖ζ μ‖=1)
    (A : Link 4 (doubleIndex n) → ℂ) (x : Site 4 n) (μ : Fin 4) :
    ‖block ζ A (x,μ)‖^2≤(1/8:ℝ)*∑ε : Cell 4,
      (‖A (cellPoint x ε,μ)‖^2+‖A (cellPoint x ε+step μ,μ)‖^2) := by
  have hs:=norm_sum_sq_le_card (fun ε : Cell 4=>cellPhase ζ ε*
    (A (cellPoint x ε,μ)+ζ μ*A (cellPoint x ε+step μ,μ)))
  norm_num only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,
    norm_mul,norm_cellPhase ζ hζ,one_mul] at hs
  have hp:=sum_le_sum (fun ε (_ : ε∈(univ : Finset (Cell 4)))=>
    norm_add_sq_le (A (cellPoint x ε,μ)) (ζ μ*A (cellPoint x ε+step μ,μ)))
  simp only [norm_mul,hζ μ,one_mul,sum_add_distrib,←mul_sum] at hp
  change ‖(1/16:ℂ)*_‖^2≤_
  rw [norm_mul,mul_pow]
  norm_num
  simp only [sum_add_distrib]
  nlinarith

theorem mass_block_le {n : ℕ} (ζ : Fin 4 → ℂ) (hζ : ∀μ,‖ζ μ‖=1)
    (A : Link 4 (doubleIndex n) → ℂ) : mass (block ζ A)≤(1/4:ℝ)*mass A := by
  have hp (μ : Fin 4) : (∑x : Site 4 n,‖block ζ A (x,μ)‖^2)≤
      (1/4:ℝ)*∑z : Site 4 (doubleIndex n),‖A (z,μ)‖^2 := by
    calc
      _ ≤ ∑x : Site 4 n,(1/8:ℝ)*∑ε : Cell 4,
          (‖A (cellPoint x ε,μ)‖^2+‖A (cellPoint x ε+step μ,μ)‖^2) :=
        sum_le_sum (fun x _=>block_point_sq_le ζ hζ A x μ)
      _ = _ := by
        rw [←mul_sum]
        simp_rw [sum_add_distrib]
        rw [MaxwellAveragedBlock.sum_cells (fun z=>‖A (z,μ)‖^2),
          MaxwellAveragedBlock.sum_cells_shift (fun z=>‖A (z,μ)‖^2) (step μ)]
        ring
  unfold mass
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,
    sum_comm (s:=univ) (t:=(univ : Finset (Fin 4))),mul_sum]
  exact sum_le_sum (fun μ _=>hp μ)

lemma sum_shift_sq {n : ℕ} (A : Link 4 n → ℂ) (μ : Fin 4) (t : Site 4 n) :
    (∑x : Site 4 n,‖A (x+t,μ)‖^2)=∑x,‖A (x,μ)‖^2 :=
  Equiv.sum_comp (Equiv.addRight t) (fun x=>‖A (x,μ)‖^2)

theorem energy_le_mass {n : ℕ} (ζ : Fin 4 → ℂ) (hζ : ∀μ,‖ζ μ‖=1)
    (A : Link 4 n → ℂ) : energy ζ A≤24*mass A := by
  have hplane (μ ν : Fin 4) :
      (∑x : Site 4 n,‖curlAt ζ A x μ ν‖^2)≤
        8*((∑x : Site 4 n,‖A (x,μ)‖^2)+(∑x : Site 4 n,‖A (x,ν)‖^2)) := by
    have hp (x : Site 4 n) : ‖curlAt ζ A x μ ν‖^2≤
        4*(‖A (x,μ)‖^2+‖A (x+step μ,ν)‖^2+‖A (x+step ν,μ)‖^2+‖A (x,ν)‖^2) := by
      have h:=norm_sum_sq_le_card (fun i : Fin 4=>
        (![A (x,μ),ζ μ*A (x+step μ,ν),-(ζ ν*A (x+step ν,μ)),-A (x,ν)] : Fin 4 → ℂ) i)
      simp only [Fin.sum_univ_four,Fintype.card_fin,Nat.cast_ofNat] at h
      change ‖A (x,μ)+ζ μ*A (x+step μ,ν)+-(ζ ν*A (x+step ν,μ))+-A (x,ν)‖^2≤
        4*(‖A (x,μ)‖^2+‖ζ μ*A (x+step μ,ν)‖^2+‖-(ζ ν*A (x+step ν,μ))‖^2+‖-A (x,ν)‖^2) at h
      simpa only [curlAt,sub_eq_add_neg,norm_neg,norm_mul,hζ,one_mul] using h
    have hs:=sum_le_sum (fun x (_ : x∈(univ : Finset (Site 4 n)))=>hp x)
    simp only [←mul_sum,sum_add_distrib,sum_shift_sq] at hs
    linarith
  change (∑p : Site 4 n × Plane 4,‖curlAt ζ A p.1 p.2.1.1 p.2.1.2‖^2)≤_
  rw [Fintype.sum_prod_type,sum_comm]
  calc
    _ ≤ ∑p : Plane 4,8*((∑x : Site 4 n,‖A (x,p.1.1)‖^2)+(∑x,‖A (x,p.1.2)‖^2)) :=
      sum_le_sum (fun p _=>hplane p.1.1 p.1.2)
    _ = 24*mass A := by
      rw [WilsonMaxwellBlock.PathBlock.sum_plane_four]
      unfold mass
      rw [Fintype.sum_prod_type,sum_comm]
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,Fin.reduceSucc]
      ring

lemma square_norm_sum_add_le {ι : Type*} [Fintype ι] (A B : ι → ℂ)
    {a b x y : ℝ} (ha : 0≤a) (hb : 0≤b) (hx : 0≤x) (hy : 0≤y)
    (hA : (∑i,‖A i‖^2)≤a*x) (hB : (∑i,‖B i‖^2)≤b*y) :
    (∑i,‖A i+B i‖^2)≤(a+b)*(x+y) := by
  calc
    _ ≤ ∑i,(‖A i‖+‖B i‖)^2 := by
      apply sum_le_sum
      intro i _
      gcongr
      exact norm_add_le _ _
    _ ≤ _ := MaxwellAveragedSoft.square_sum_add_le _ _ ha hb hx hy hA hB

lemma energy_add_le {n : ℕ} (ζ : Fin 4 → ℂ) (A B : Link 4 n → ℂ)
    {a b x y : ℝ} (ha : 0≤a) (hb : 0≤b) (hx : 0≤x) (hy : 0≤y)
    (hA : energy ζ A≤a*x) (hB : energy ζ B≤b*y) :
    energy ζ (A+B)≤(a+b)*(x+y) := by
  have he (p : Plaquette 4 n) : curlAt ζ (A+B) p.1 p.2.1.1 p.2.1.2=
      curlAt ζ A p.1 p.2.1.1 p.2.1.2+curlAt ζ B p.1 p.2.1.1 p.2.1.2 := by
    simp only [curlAt,Pi.add_apply]
    ring
  simp only [energy,he]
  exact square_norm_sum_add_le _ _ ha hb hx hy hA hB

lemma mass_iterate_le (n : ℕ) : ∀j (ζ : Fin 4 → ℂ),
    (∀μ,‖ζ μ‖=1) → ∀A : Link 4 (scaleIndex n j) → ℂ,
      mass (iterate n j ζ A)≤(1/4:ℝ)^j*mass A := by
  intro j
  induction j with
  | zero=>intro ζ hζ A;simp only [iterate,pow_zero,one_mul];exact le_rfl
  | succ j ih=>
    intro ζ hζ A
    have hz : ∀μ,‖(ζ μ)^2‖=1 := by intro μ;rw [norm_pow,hζ μ];norm_num
    calc
      _ ≤ (1/4:ℝ)^j*mass (block ζ A) := ih _ hz _
      _ ≤ (1/4:ℝ)^j*((1/4:ℝ)*mass A) :=
        mul_le_mul_of_nonneg_left (mass_block_le ζ hζ A) (by positivity)
      _ = _ := by rw [pow_succ];ring

lemma block_add {n : ℕ} (ζ : Fin 4 → ℂ) (A B : Link 4 (doubleIndex n) → ℂ) :
    block ζ (A+B)=block ζ A+block ζ B := by
  ext l
  simp only [block,Pi.add_apply,mul_add,sum_add_distrib]
  ring

lemma iterate_add (n : ℕ) : ∀j (ζ : Fin 4 → ℂ)
    (A B : Link 4 (scaleIndex n j) → ℂ),
    iterate n j ζ (A+B)=iterate n j ζ A+iterate n j ζ B := by
  intro j
  induction j with
  | zero=>intro ζ A B;rfl
  | succ j ih=>intro ζ A B;change iterate n j _ (block ζ (A+B))=_;rw [block_add,ih];rfl

def History (n : ℕ) : ℕ → Type
  | 0=>Link 4 n → ℂ
  | j+1=>(Link 4 (scaleIndex n (j+1)) → ℂ) × History n j

def finest (n : ℕ) : (j : ℕ) → History n j → Link 4 (scaleIndex n j) → ℂ
  | 0,A=>A
  | _+1,h=>h.1

def coarse (n : ℕ) : (j : ℕ) → History n j → Link 4 n → ℂ
  | 0,A=>A
  | j+1,h=>coarse n j h.2

def mismatch (ζ : ℕ → Fin 4 → ℂ) (n j : ℕ) (h : History n (j+1)) :
    Link 4 (scaleIndex n j) → ℂ :=
  finest n j h.2-block (ζ (j+1)) h.1

def penalty (ζ : ℕ → Fin 4 → ℂ) (n : ℕ) : (j : ℕ) → History n j → ℝ
  | 0,_=>0
  | j+1,h=>penalty ζ n j h.2+mass (mismatch ζ n j h)

def propagatedError (ζ : ℕ → Fin 4 → ℂ) (n : ℕ) : (j : ℕ) → History n j → Link 4 n → ℂ
  | 0,_=>0
  | j+1,h=>propagatedError ζ n j h.2+iterate n j (ζ j) (mismatch ζ n j h)

lemma penalty_nonneg (ζ : ℕ → Fin 4 → ℂ) (n : ℕ) :
    ∀j (h : History n j),0≤penalty ζ n j h := by
  intro j
  induction j with
  | zero=>intro h;exact le_rfl
  | succ j ih=>intro h;exact add_nonneg (ih _) (mass_nonneg _)

theorem mass_propagatedError_le (ζ : ℕ → Fin 4 → ℂ) (hζ : ∀k μ,‖ζ k μ‖=1)
    (n : ℕ) : ∀j (h : History n j),
      mass (propagatedError ζ n j h)≤geometricWeight j*penalty ζ n j h := by
  intro j
  induction j with
  | zero=>intro h;simp only [propagatedError,mass,Pi.zero_apply,norm_zero,zero_pow (by decide : 2≠0),sum_const_zero,penalty,mul_zero];exact le_rfl
  | succ j ih=>
    intro h
    exact square_norm_sum_add_le _ _ (geometricWeight_nonneg j) (by positivity)
      (penalty_nonneg ζ n j h.2) (mass_nonneg _) (ih _) (mass_iterate_le n j _ (hζ j) _)

lemma scaledPhase_eq (ζ : ℕ → Fin 4 → ℂ)
    (hscale : ∀k μ,ζ k μ=(ζ (k+1) μ)^2) :
    ∀j,scaledPhase j (ζ j)=ζ 0 := by
  intro j
  induction j with
  | zero=>rfl
  | succ j ih=>
    change scaledPhase j (fun μ=>(ζ (j+1) μ)^2)=ζ 0
    have hz : (fun μ=>(ζ (j+1) μ)^2)=ζ j:=funext (fun μ=>(hscale j μ).symm)
    rw [hz,ih]

theorem coarse_eq (ζ : ℕ → Fin 4 → ℂ)
    (hscale : ∀k μ,ζ k μ=(ζ (k+1) μ)^2) (n : ℕ) :
    ∀j (h : History n j),
      coarse n j h=iterate n j (ζ j) (finest n j h)+propagatedError ζ n j h := by
  intro j
  induction j with
  | zero=>intro h;simp only [coarse,finest,iterate,propagatedError,add_zero]
  | succ j ih=>
    intro h
    have he : finest n j h.2=block (ζ (j+1)) h.1+mismatch ζ n j h := by
      rw [mismatch]
      abel
    have hz : (fun μ=>(ζ (j+1) μ)^2)=ζ j:=funext (fun μ=>(hscale j μ).symm)
    change coarse n j h.2=iterate n j _ (block (ζ (j+1)) h.1)+
      (propagatedError ζ n j h.2+iterate n j (ζ j) (mismatch ζ n j h))
    rw [hz,ih,he,iterate_add]
    abel

/-- The coefficient precedes volume, elimination depth, and compatible unitary phases.
Every intermediate mismatch is retained with its actual counting measure. -/
theorem uniform_history_coercivity {α : ℝ} (hα : 0<α)
    (ζ : ℕ → Fin 4 → ℂ) (hζ : ∀k μ,‖ζ k μ‖=1)
    (hscale : ∀k μ,ζ k μ=(ζ (k+1) μ)^2) (n j : ℕ) (h : History n j) :
    softRate α*energy (ζ 0) (coarse n j h)≤
      energy (ζ j) (finest n j h)+α*penalty ζ n j h := by
  have hP:=penalty_nonneg ζ n j h
  have herror : energy (ζ 0) (propagatedError ζ n j h)≤32*penalty ζ n j h := by
    have hm:=mass_propagatedError_le ζ hζ n j h
    have hw:=mul_le_mul_of_nonneg_right (geometricWeight_le j) hP
    have hc:=energy_le_mass (ζ 0) (hζ 0) (propagatedError ζ n j h)
    nlinarith
  have hnoise : energy (ζ 0) (propagatedError ζ n j h)≤(32/α)*(α*penalty ζ n j h) := by
    convert herror using 1
    field_simp
  have hf:=energy_iterate_le n j (ζ j) (hζ j) (finest n j h)
  rw [scaledPhase_eq ζ hscale j] at hf
  have he:=energy_add_le (ζ 0) (iterate n j (ζ j) (finest n j h)) (propagatedError ζ n j h)
    (a:=1) (b:=32/α) (x:=energy (ζ j) (finest n j h)) (y:=α*penalty ζ n j h)
    (by norm_num) (div_nonneg (by norm_num) hα.le)
    (sum_nonneg (fun _ _=>sq_nonneg _)) (mul_nonneg hα.le hP)
    (by simpa only [one_mul] using hf) hnoise
  rw [←coarse_eq ζ hscale n j h] at he
  have hi:=mul_le_mul_of_nonneg_left he (softRate_pos hα).le
  have hc : softRate α*(1+32/α)=1 := by unfold softRate;field_simp
  simpa only [←mul_assoc,hc,one_mul] using hi

end Mettapedia.QuantumTheory.YangMills.MaxwellAveragedBackgroundSoft
