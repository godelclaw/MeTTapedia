import Mettapedia.Analysis.FiniteDifferenceBounds
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Lean.Elab.Tactic.Omega

/-!
# Uniform localization of sampled periodic symbols

Let a smooth `2*pi`-periodic complex function have derivative bounds
`norm(f^(k)(x))<=k!*B/(R/2)^k` for all orders and real x, with `R>0`.
Its normalized Fourier coefficient on every cyclic grid has norm at most
`2*B*exp(-(R/(2*pi))*abs(centered displacement))`. The constants precede
the grid size, and the zero frequency is included.

The proof is finite: differences multiply a Fourier coefficient by the
character's increment. Uniform derivative bounds control every difference;
summing the resulting factorial inequalities gives the exponential bound.
The chord lower bound pays the centered cyclic distance exactly. Splitting
one coordinate of a finite product grid preserves the same constants in
any positive finite dimension. No infinite-grid convergence is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset Filter Metric
open scoped Topology ContDiff Classical
namespace Mettapedia.Analysis.FiniteFourierLocalization
open FiniteDifferenceBounds
open scoped Topology ContDiff

def mesh (T : ℝ) (N : ℕ) : ℝ:=T/N

def coefficient (T : ℝ) (N : ℕ) [NeZero N] (χ : AddChar (ZMod N) ℂ) (f : ℝ → ℂ) : ℂ:=
  (N:ℂ)⁻¹*∑r : ZMod N,star (χ r)*f (mesh T N*(r.val:ℝ))

lemma sample_succ (T : ℝ) (N : ℕ) [NeZero N] (f : ℝ → ℂ) (hf : Function.Periodic f T) (r : ZMod N) :
    f (mesh T N*(r.val:ℝ)+mesh T N)=f (mesh T N*((r+1).val:ℝ)) := by
  have hN : N≠0:=NeZero.ne N
  have hNR : (N:ℝ)≠0:=Nat.cast_ne_zero.mpr hN
  have hv : (r+1).val=(r.val+1)%N:=by
    rw [ZMod.val_add,ZMod.val_one_eq_one_mod,Nat.add_mod_mod]
  have hr : r.val+1≤N:=Nat.succ_le_of_lt (ZMod.val_lt r)
  by_cases h : r.val+1=N
  · rw [hv,h,Nat.mod_self,Nat.cast_zero,mul_zero]
    have hc : mesh T N*(r.val:ℝ)+mesh T N=T := by
      have hh : (r.val:ℝ)+1=N:=by exact_mod_cast h
      unfold mesh
      calc
        _=(T/(N:ℝ))*((r.val:ℝ)+1):=by ring
        _=T:=by rw [hh];exact div_mul_cancel₀ T hNR
    rw [hc]
    simpa only [zero_add] using hf 0
  · have hr' : r.val+1<N:=by omega
    rw [hv,Nat.mod_eq_of_lt hr',Nat.cast_add,Nat.cast_one]
    congr 1
    ring

lemma star_char_succ (N : ℕ) [NeZero N] (χ : AddChar (ZMod N) ℂ) (r : ZMod N) :
    star (χ r)=χ 1*star (χ (r+1)) := by
  have hn : χ 1*star (χ 1)=1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,AddChar.norm_apply]
    norm_num
  rw [AddChar.map_add_eq_mul,star_mul]
  calc
    _=(χ 1*star (χ 1))*star (χ r):=by rw [hn,one_mul]
    _=_:=by ring

lemma coefficient_sub (T : ℝ) (N : ℕ) [NeZero N] (χ : AddChar (ZMod N) ℂ) (f g : ℝ → ℂ) :
    coefficient T N χ (fun x=>f x-g x)=coefficient T N χ f-coefficient T N χ g := by
  simp only [coefficient,mul_sub,sum_sub_distrib]

lemma coefficient_shift (T : ℝ) (N : ℕ) [NeZero N] (χ : AddChar (ZMod N) ℂ) (f : ℝ → ℂ)
    (hf : Function.Periodic f T) :
    coefficient T N χ (fun x=>f (x+mesh T N))=χ 1*coefficient T N χ f := by
  unfold coefficient
  simp_rw [sample_succ T N f hf]
  have he:=Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun r : ZMod N=>star (χ r)*f (mesh T N*(r.val:ℝ)))
  change (∑r : ZMod N,star (χ (r+1))*f (mesh T N*((r+1).val:ℝ)))=
    ∑r : ZMod N,star (χ r)*f (mesh T N*(r.val:ℝ)) at he
  have hs : (∑r : ZMod N,star (χ r)*f (mesh T N*((r+1).val:ℝ)))=
      χ 1*∑r : ZMod N,star (χ (r+1))*f (mesh T N*((r+1).val:ℝ)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    rw [star_char_succ N χ r]
    ring
  rw [hs,he]
  ring

lemma coefficient_difference (T : ℝ) (N : ℕ) [NeZero N] (χ : AddChar (ZMod N) ℂ) (f : ℝ → ℂ)
    (hf : Function.Periodic f T) (k : ℕ) :
    coefficient T N χ (difference (mesh T N) f k)=(χ 1-1)^k*coefficient T N χ f := by
  induction k with
  | zero=>simp only [difference,pow_zero,one_mul]
  | succ k ih=>
    rw [difference,coefficient_sub,coefficient_shift T N χ _ (difference_periodic hf _ k),ih,pow_succ]
    ring

lemma coefficient_norm_le (T : ℝ) (N : ℕ) [NeZero N] (χ : AddChar (ZMod N) ℂ) (f : ℝ → ℂ)
    (M : ℝ) (hb : ∀x,‖f x‖≤M) : ‖coefficient T N χ f‖≤M := by
  have hN : (0:ℝ)<N:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [coefficient,norm_mul,norm_inv,Complex.norm_natCast]
  calc
    _≤(N:ℝ)⁻¹*∑r : ZMod N,‖star (χ r)*f (mesh T N*(r.val:ℝ))‖:=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN.le)
    _≤(N:ℝ)⁻¹*∑_ : ZMod N,M:=mul_le_mul_of_nonneg_left (sum_le_sum (fun r _=>by
      rw [norm_mul,norm_star,AddChar.norm_apply,one_mul]
      exact hb _)) (inv_nonneg.mpr hN.le)
    _=M:=by simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul];field_simp

theorem coefficient_exp_decay (T : ℝ) (hT : 0<T) (N : ℕ) [NeZero N]
    (χ : AddChar (ZMod N) ℂ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hperiod : Function.Periodic f T)
    {R B : ℝ} (hR : 0<R)
    (hb : ∀k : ℕ,∀x : ℝ,‖iteratedDeriv k f x‖≤(k.factorial:ℝ)*B/(R/2)^k) :
    ‖coefficient T N χ f‖≤2*B*Real.exp (-R*‖χ 1-1‖/(4*mesh T N)) := by
  let h:=mesh T N
  let δ:=‖χ 1-1‖
  let a:=‖coefficient T N χ f‖
  have hh : 0<h:=div_pos hT (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N)))
  have hfactorial (k : ℕ) : a*(R*δ/(2*h))^k≤B*(k.factorial:ℝ) := by
    have hd:=coefficient_norm_le T N χ (difference h f k)
      (|h|^k*((k.factorial:ℝ)*B/(R/2)^k))
      (fun x=>difference_norm_le h k f hf _ (hb k) x)
    rw [coefficient_difference T N χ f hperiod k,norm_mul,norm_pow] at hd
    have hm:=mul_le_mul_of_nonneg_right hd (pow_nonneg (by positivity : (0:ℝ)≤R/(2*h)) k)
    change (δ^k*a)*(R/(2*h))^k≤_ at hm
    calc
      a*(R*δ/(2*h))^k=(δ^k*a)*(R/(2*h))^k:=by ring
      _≤(|h|^k*((k.factorial:ℝ)*B/(R/2)^k))*(R/(2*h))^k:=hm
      _=B*(k.factorial:ℝ):=by
        rw [abs_of_pos hh]
        simp only [div_pow,mul_pow]
        field_simp
  have hc:=factorial_bounds_exp_decay a B (R*δ/(2*h)) hfactorial
  calc
    _≤2*B*Real.exp (-(R*δ/(2*h))/2):=hc
    _=2*B*Real.exp (-R*‖χ 1-1‖/(4*mesh T N)):=by
      congr 2
      dsimp only [δ,h]
      ring

def complexCharacter (N : ℕ) [NeZero N] (r : ZMod N) : AddChar (ZMod N) ℂ:=
  Circle.coeHom.compAddChar (AddChar.zmod N r)

lemma complexCharacter_one (N : ℕ) [NeZero N] (r : ZMod N) :
    complexCharacter N r 1=(Circle.exp (2*Real.pi*(r.valMinAbs:ℝ)/(N:ℝ)):ℂ) := by
  change ((AddChar.zmod N r) 1:ℂ)=_
  calc
    _=((AddChar.zmod N (r.valMinAbs:ZMod N)) (1:ℤ):ℂ):=by rw [ZMod.coe_valMinAbs];norm_num only [Int.cast_one]
    _=(Circle.exp (2*Real.pi*((r.valMinAbs:ℝ)*1/(N:ℝ))):ℂ):=by rw [AddChar.zmod_intCast];norm_num
    _=_:=by congr 2;ring

lemma chord_lower (N q : ℝ) (hN : 0<N) (hq : |q|≤N/2) :
    4*|q|/N≤‖(Circle.exp (2*Real.pi*q/N):ℂ)-1‖ := by
  have hangle : |Real.pi*q/N|≤Real.pi/2 := by
    rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos hN]
    apply (div_le_iff₀ hN).mpr
    nlinarith [mul_le_mul_of_nonneg_left hq Real.pi_pos.le]
  have hs:=Real.mul_abs_le_abs_sin hangle
  have habs : |Real.pi*q/N|=Real.pi*|q|/N:=by
    rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos hN]
  have hleft : 4*|q|/N=2*((2/Real.pi)*|Real.pi*q/N|) := by
    rw [habs]
    field_simp
    ring
  have he : ‖(Circle.exp (2*Real.pi*q/N):ℂ)-1‖=2*|Real.sin (Real.pi*q/N)| := by
    rw [Circle.coe_exp,mul_comm ((2*Real.pi*q/N:ℝ):ℂ) Complex.I,
      Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul]
    norm_num only [abs_of_pos (by norm_num : (0:ℝ)<2)]
    rw [show (2*Real.pi*q/N)/2=Real.pi*q/N by ring]
  rw [he,hleft]
  exact mul_le_mul_of_nonneg_left hs (by norm_num)

lemma character_frequency_lower (N : ℕ) [NeZero N] (r : ZMod N) :
    4*(r.valMinAbs.natAbs:ℝ)/(N:ℝ)≤‖complexCharacter N r 1-1‖ := by
  rw [complexCharacter_one]
  have hh:=r.valMinAbs_mem_Ioc
  have hN : (0:ℝ)<N:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hlo : -(N:ℝ)<(r.valMinAbs:ℝ)*2:=by exact_mod_cast hh.1
  have hhi : (r.valMinAbs:ℝ)*2≤(N:ℝ):=by exact_mod_cast hh.2
  have hq : |(r.valMinAbs:ℝ)|≤(N:ℝ)/2:=abs_le.mpr ⟨by linarith,by linarith⟩
  simpa only [Nat.cast_natAbs,Int.cast_abs] using chord_lower (N:ℝ) (r.valMinAbs:ℝ) hN hq

theorem coefficient_zmod_exp_decay (N : ℕ) [NeZero N] (r : ZMod N) (f : ℝ → ℂ)
    (hf : ContDiff ℝ ∞ f) (hperiod : Function.Periodic f (2*Real.pi))
    {R B : ℝ} (hR : 0<R)
    (hb : ∀k : ℕ,∀x : ℝ,‖iteratedDeriv k f x‖≤(k.factorial:ℝ)*B/(R/2)^k) :
    ‖coefficient (2*Real.pi) N (complexCharacter N r) f‖≤
      2*B*Real.exp (-(R/(2*Real.pi))*(r.valMinAbs.natAbs:ℝ)) := by
  have hB : 0≤B:=le_trans (norm_nonneg (f 0)) (by simpa using hb 0 0)
  have hN : (0:ℝ)<N:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hd:=character_frequency_lower N r
  have hscale : R/(2*Real.pi)*(r.valMinAbs.natAbs:ℝ)≤
      R*‖complexCharacter N r 1-1‖/(4*mesh (2*Real.pi) N) := by
    have hmul:=mul_le_mul_of_nonneg_left hd hR.le
    have h0 : 0<4*mesh (2*Real.pi) N:=by unfold mesh;positivity
    apply (le_div_iff₀ h0).mpr
    have he : R/(2*Real.pi)*(r.valMinAbs.natAbs:ℝ)*(4*mesh (2*Real.pi) N)=
        R*(4*(r.valMinAbs.natAbs:ℝ)/(N:ℝ)) := by unfold mesh;field_simp
    rw [he]
    exact hmul
  exact (coefficient_exp_decay (2*Real.pi) (by positivity) N (complexCharacter N r) f hf hperiod hR hb).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by simpa only [neg_mul,neg_div] using neg_le_neg hscale)) (by positivity))

def multiCoefficient (T : ℝ) (N d : ℕ) [NeZero N] (r : Fin (d+1) → ZMod N)
    (f : (Fin (d+1) → ℝ) → ℂ) (θ : Fin (d+1) → ℝ) : ℂ:=
  ((N:ℂ)^(d+1))⁻¹*∑p : Fin (d+1) → ZMod N,
    (∏μ : Fin (d+1),star (complexCharacter N (r μ) (p μ)))*
      f (fun μ=>θ μ+mesh T N*(p μ).val)

lemma multiCoefficient_split (T : ℝ) (N d : ℕ) [NeZero N] (r : Fin (d+1) → ZMod N)
    (f : (Fin (d+1) → ℝ) → ℂ) (θ : Fin (d+1) → ℝ) (ν : Fin (d+1)) :
    multiCoefficient T N d r f θ=((N:ℂ)^d)⁻¹*∑a : Fin d → ZMod N,
      (∏i : Fin d,star (complexCharacter N (r (ν.succAbove i)) (a i)))*
        coefficient T N (complexCharacter N (r ν))
          (fun s=>f (ν.insertNth (θ ν+s) (fun i=>θ (ν.succAbove i)+mesh T N*(a i).val))) := by
  let e:=Fin.insertNthEquiv (fun _ : Fin (d+1)=>ZMod N) ν
  have hsum:=Equiv.sum_comp e (fun p : Fin (d+1) → ZMod N=>
    (∏μ : Fin (d+1),star (complexCharacter N (r μ) (p μ)))*f (fun μ=>θ μ+mesh T N*(p μ).val))
  have hw (a : Fin d → ZMod N) (t : ZMod N) :
      (∏μ : Fin (d+1),star (complexCharacter N (r μ) (ν.insertNth (α:=fun _ : Fin (d+1)=>ZMod N) t a μ)))=
        star (complexCharacter N (r ν) t)*(∏i : Fin d,star (complexCharacter N (r (ν.succAbove i)) (a i))) := by
    rw [Fin.prod_univ_succAbove _ ν]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  have hp (a : Fin d → ZMod N) (t : ZMod N) :
      (fun μ=>θ μ+mesh T N*((ν.insertNth (α:=fun _ : Fin (d+1)=>ZMod N) t a μ).val:ℝ))=
        ν.insertNth (θ ν+mesh T N*(t.val:ℝ)) (fun i=>θ (ν.succAbove i)+mesh T N*(a i).val) := by
    funext μ
    obtain h | ⟨i,h⟩:=ν.eq_self_or_eq_succAbove μ
    · subst μ;simp only [Fin.insertNth_apply_same]
    · subst μ;simp only [Fin.insertNth_apply_succAbove]
  unfold multiCoefficient
  rw [←hsum,Fintype.sum_prod_type,sum_comm]
  simp only [e,Fin.insertNthEquiv,Equiv.coe_fn_mk]
  simp_rw [hw,hp]
  simp only [coefficient,mul_sum]
  rw [pow_succ,mul_inv_rev]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro t _
  ring

lemma multiCoefficient_norm_le_slices (T : ℝ) (N d : ℕ) [NeZero N] (r : Fin (d+1) → ZMod N)
    (f : (Fin (d+1) → ℝ) → ℂ) (θ : Fin (d+1) → ℝ) (ν : Fin (d+1))
    (M : ℝ) (hb : ∀a : Fin d → ZMod N,
      ‖coefficient T N (complexCharacter N (r ν))
        (fun s=>f (ν.insertNth (θ ν+s) (fun i=>θ (ν.succAbove i)+mesh T N*(a i).val)))‖≤M) :
    ‖multiCoefficient T N d r f θ‖≤M := by
  rw [multiCoefficient_split T N d r f θ ν,norm_mul,norm_inv,norm_pow,Complex.norm_natCast]
  have hN : (0:ℝ)<N:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  calc
    _≤((N:ℝ)^d)⁻¹*∑a : Fin d → ZMod N,
        ‖(∏i : Fin d,star (complexCharacter N (r (ν.succAbove i)) (a i)))*
          coefficient T N (complexCharacter N (r ν))
            (fun s=>f (ν.insertNth (θ ν+s) (fun i=>θ (ν.succAbove i)+mesh T N*(a i).val)))‖:=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _≤((N:ℝ)^d)⁻¹*∑_ : Fin d → ZMod N,M:=mul_le_mul_of_nonneg_left (sum_le_sum (fun a _=>by
      rw [norm_mul,norm_prod]
      simp only [norm_star,AddChar.norm_apply,prod_const_one,one_mul]
      exact hb a)) (by positivity)
    _=M:=by
      simp only [sum_const,card_univ,Fintype.card_fun,ZMod.card,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
      field_simp

theorem multiCoefficient_zmod_exp_decay (N d : ℕ) [NeZero N] (r : Fin (d+1) → ZMod N)
    (f : (Fin (d+1) → ℝ) → ℂ) (θ : Fin (d+1) → ℝ) (ν : Fin (d+1))
    {R B : ℝ} (hR : 0<R)
    (hf : ∀b : Fin d → ℝ,ContDiff ℝ ∞ (fun x : ℝ=>f (ν.insertNth x b)))
    (hp : ∀b : Fin d → ℝ,Function.Periodic (fun x : ℝ=>f (ν.insertNth x b)) (2*Real.pi))
    (hb : ∀b : Fin d → ℝ,∀k : ℕ,∀x : ℝ,
      ‖iteratedDeriv k (fun y : ℝ=>f (ν.insertNth y b)) x‖≤(k.factorial:ℝ)*B/(R/2)^k) :
    ‖multiCoefficient (2*Real.pi) N d r f θ‖≤
      2*B*Real.exp (-(R/(2*Real.pi))*((r ν).valMinAbs.natAbs:ℝ)) := by
  apply multiCoefficient_norm_le_slices (2*Real.pi) N d r f θ ν
  intro a
  let b:=fun i : Fin d=>θ (ν.succAbove i)+mesh (2*Real.pi) N*(a i).val
  let g:=fun x : ℝ=>f (ν.insertNth x b)
  have hgf : ContDiff ℝ ∞ (fun x : ℝ=>g (θ ν+x)):=
    (hf b).comp (contDiff_const.add contDiff_id)
  have hgp : Function.Periodic (fun x : ℝ=>g (θ ν+x)) (2*Real.pi) := by
    intro x
    change g (θ ν+(x+2*Real.pi))=g (θ ν+x)
    rw [←add_assoc]
    exact hp b (θ ν+x)
  have hgb (k : ℕ) (x : ℝ) : ‖iteratedDeriv k (fun y : ℝ=>g (θ ν+y)) x‖≤(k.factorial:ℝ)*B/(R/2)^k := by
    have he:=congrFun (iteratedDeriv_comp_const_add k g (θ ν)) x
    rw [he]
    exact hb b k (θ ν+x)
  exact coefficient_zmod_exp_decay N (r ν) _ hgf hgp hR hgb

#print axioms coefficient_exp_decay
#print axioms coefficient_zmod_exp_decay
#print axioms multiCoefficient_zmod_exp_decay

end Mettapedia.Analysis.FiniteFourierLocalization
