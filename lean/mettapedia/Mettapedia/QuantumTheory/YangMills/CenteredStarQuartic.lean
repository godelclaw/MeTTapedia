import Mettapedia.QuantumTheory.YangMills.CenteredStar

/-!
# Sharp fourth-order tests for a repeated centered star

A single family of eight unit arrows has two squared radii moving
at least linearly, one from each of the stationary values associated
with zero drift. The cost of repeating the same arrows is at most
quartic. Radii and costs here use the rows scaled by the fourth power
of the lattice side, as in the aligned equations.
-/

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace
open Finset

namespace Mettapedia.QuantumTheory.YangMills.CenteredStar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Twice the mismatch of each arrow with its unnormalized row.
This is the sum of noise squares times the fourth power of the side. -/
def repeatCost (k : ℕ) (u : Index → E) :=
  ∑ i, 2 * (‖row k u i‖ - ⟪u i, row k u i⟫)

namespace Quartic

private theorem parameters {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : |t| ≤ 1/4) :
    ∃ s p z l : ℝ, s^2+p^2 = 1 ∧ 1/2 ≤ p ∧ p ≤ 1 ∧
        2*k*z = t*s ∧ 4*common k*z*s = t ∧ z^2+l^2 = 1 ∧
        z^2 ≤ t^2 ∧ 1/2 ≤ l ∧ l ≤ 1 := by
  have hK : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hkc : 2*k < common k := by
    have hh := common_bound hk
    unfold side at hh
    nlinarith
  have hc : 0 < common k := by linarith
  let s := Real.sqrt (k/(2*common k))
  have hs : s^2 = k/(2*common k) := Real.sq_sqrt (by positivity)
  have hs' : s^2 ≤ 1/4 := by
    rw [hs]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  let p := Real.sqrt (1-s^2)
  have hp : p^2 = 1-s^2 := Real.sq_sqrt (by linarith)
  have hp' : 0 ≤ p := Real.sqrt_nonneg _
  let z := t*s/(2*k)
  have hK' : (0:ℝ) < k := by linarith
  have hz : 2*k*z = t*s := mul_div_cancel₀ _ (by positivity)
  have hz' : 4*common k*z*s = t := by
    unfold z
    calc
      _ = t*(2*common k)*s^2/k := by ring
      _ = t := by rw [hs]; field_simp
  have hzt : z^2 ≤ t^2 := by
    have hh := congrArg (fun u : ℝ => u^2) hz
    nlinarith only [hh,mul_le_mul_of_nonneg_left hs' (sq_nonneg t),sq_nonneg t,
      mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ (k:ℝ)^2 by nlinarith) (sq_nonneg z)]
  have ht' : t^2 ≤ 1/16 := by nlinarith [sq_abs t,abs_nonneg t]
  let l := Real.sqrt (1-z^2)
  have hl : l^2 = 1-z^2 := Real.sq_sqrt (by linarith)
  have hl' : 0 ≤ l := Real.sqrt_nonneg _
  exact ⟨s,p,z,l,by linarith,by nlinarith,by nlinarith [sq_nonneg s],hz,hz',
    by linarith,hzt,by nlinarith,by nlinarith [sq_nonneg z]⟩

private theorem unit {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (huw : ⟪u,w⟫ = 0) {s p : ℝ} (h : s^2+p^2 = 1) :
    ‖s • u + p • w‖ = 1 := by
  have hn := norm_add_sq_real (s • u) (p • w)
  rw [real_inner_smul_left, real_inner_smul_right, huw,norm_smul,norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, hu, hw, mul_one, mul_one, sq_abs,sq_abs] at hn
  nlinarith only [hn,h,norm_nonneg (s • u+p • w)]

private theorem rotate {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (huw : ⟪u,w⟫ = 0) {s p : ℝ} (h : s^2+p^2 = 1) :
    ‖s • u + (-p) • w‖ = 1 ∧ ‖p • u+s • w‖ = 1 ∧
      ⟪s • u+(-p) • w,p • u+s • w⟫ = 0 ∧
      u = s • (s • u+(-p) • w) + p • (p • u+s • w) := by
  refine ⟨unit hu hw huw (by linarith), unit hu hw huw (by linarith),?_,?_⟩
  · simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hu,hw,huw,show ⟪w,u⟫=0 by rw [real_inner_comm,huw]]
    ring
  · calc
      _ = (s^2+p^2) • u := by rw [h,one_smul]
      _ = _ := by module


private theorem scalar {b a p t l z : ℝ} (ha : 3 ≤ a)
    (hp : 1/2 ≤ p) (hp' : p ≤ 1) (ht : |t| ≤ 1/4) (hl : |l| ≤ 1)
    (hz : z^2+l^2 = 1) (hzt : z^2 ≤ t^2)
    (_hb : 0 ≤ b) (he : b^2 = a^2+(t*p)^2+2*a*(t*p)*l) :
    2*(b-(a+t*p*l)) ≤ t^4 ∧
      (1/2 ≤ l → t^2 ≤ t*(b^2-a^2)) := by
  have hp0 : 0 ≤ p := by linarith
  have hpt : |t*p*l| ≤ 1/4 := by
    rw [abs_mul,abs_mul,abs_of_nonneg hp0]
    simpa using mul_le_mul (mul_le_mul ht hp' hp0 (by norm_num)) hl (abs_nonneg _)
      (by norm_num : (0:ℝ) ≤ 1/4*1)
  have hc : 2 ≤ a+t*p*l := by linarith [(abs_le.mp hpt).1]
  have h0 : b^2-(a+t*p*l)^2 = t^2*p^2*z^2 := by rw [he,show z^2=1-l^2 by linarith]; ring
  have h1 : t^2*p^2*z^2 ≤ t^4 := by
    calc
      _ ≤ t^2*1*t^2 := mul_le_mul (mul_le_mul_of_nonneg_left
          (by nlinarith : p^2 ≤ 1) (sq_nonneg t)) hzt (sq_nonneg _) (by positivity)
      _ = _ := by ring
  constructor
  · rcases le_total b (a+t*p*l) with h|h
    · linarith [show 0 ≤ t^4 by positivity]
    nlinarith only [h0,h1,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ b+(a+t*p*l)-2 by linarith)]
  · intro hl'
    have h2 : 1 ≤ 2*a*p*l+t*p^2 := by
      have hh := mul_le_mul ha (show 1/4 ≤ p*l by nlinarith) (by norm_num) (by linarith)
      nlinarith only [hh,mul_le_mul_of_nonneg_right (abs_le.mp ht).1 (sq_nonneg p),
        show p^2 ≤ 1 by nlinarith]
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg t)]

private theorem cost {u v : E} (hu : ‖u‖=1) (hv : ‖v‖=1) {l : ℝ} (huv : ⟪u,v⟫=l)
    {a t p z : ℝ} (ha : 3 ≤ a) (hp : 1/2 ≤ p) (hp' : p ≤ 1)
    (ht : |t| ≤ 1/4) (hl : |l| ≤ 1) (hz : z^2+l^2 = 1) (hzt : z^2 ≤ t^2) :
    let b := a • u + (t*p) • v
    2*(‖b‖-⟪u,b⟫) ≤ t^4 ∧ (1/2 ≤ l → t^2 ≤ t*(‖b‖^2-a^2)) := by
  dsimp only
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,huv,
    real_inner_self_eq_norm_sq,hu,one_pow,mul_one]
  refine scalar ha hp hp' ht hl hz hzt (norm_nonneg _) ?_
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,huv,norm_smul,norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, hu, hv, mul_one, mul_one, sq_abs,sq_abs]
  ring


private def gaps (k : ℕ) (g x y : E) := g+((k:ℝ)+1) • x - (k:ℝ) • y

private theorem tilted {u v : E} (hu : ‖u‖=1) (hv : ‖v‖=1) (huv : ⟪u,v⟫=0)
    {k : ℕ} (hk : 1 ≤ k) {s p t z l : ℝ} (hp : 1/2 ≤ p) (hp' : p ≤ 1)
    (ht : |t| ≤ 1/4) (hl : |l| ≤ 1) (hz : z^2+l^2 = 1) (hzt : z^2 ≤ t^2)
    (hs : 2*k*z = t*s) :
    let x := z • u + l • v
    let y := z • u + (-l) • v
    let b := gaps k (t • (s • u + p • v)) x y
    ‖x‖ = 1 ∧ 2*(‖b‖-⟪x,b⟫) ≤ t^4 ∧
          (1/2 ≤ l → t^2 ≤ t*(‖b‖^2-(side k)^2)) := by
  dsimp only
  have ha : 3 ≤ side k := by
    have : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    unfold side
    linarith
  have he : gaps k (t • (s • u + p • v)) (z • u+l • v) (z • u+(-l) • v) =
      side k • (z • u+l • v) + (t*p) • v := by
    unfold gaps side
    rw [smul_add,smul_smul t s,← hs]
    module
  rw [he]
  refine ⟨unit hu hv huv hz, cost (unit hu hv huv hz) hv ?_ ha hp hp' ht hl hz hzt⟩
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,huv,
    real_inner_self_eq_norm_sq,hv]
  ring

private theorem ax (k : ℕ) {u : E} (hu : ‖u‖ = 1) {t : ℝ} (ht : |t| ≤ 1/4) :
    let b := gaps k (t • u) u u
    ‖b‖ = 1+t ∧ 2*(‖b‖-⟪u,b⟫) ≤ t^4 := by
  dsimp only
  rw [show gaps k (t • u) u u = (1+t) • u by unfold gaps; module]
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [(abs_le.mp ht).1] : 0 ≤ 1+t),
    hu,real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
  exact ⟨by ring, by nlinarith [show 0 ≤ t^4 by positivity]⟩


private def make (v x y x' y' : E) (i : Index) : E :=
  match i.val with
  | 0 => v
  | 1 => -v
  | 2 => x
  | 3 => y
  | 4 => v
  | 5 => -v
  | 6 => x'
  | _ => y'

omit [InnerProductSpace ℝ E] in
private theorem total (v x y x' y' : E) :
    ∑ i, make v x y x' y' i = x+y+x'+y' := by
  simp only [Index, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change v+(-v+(x+(y+(v+(-v+(x'+(y'+0))))))) = _
  abel

private theorem assembly (k : ℕ) {t : ℝ} (v x y x' y' : E)
    (hg : drift k (make v x y x' y') = t • v)
    (h₀ : ‖gaps k (t • v) v v‖ = 1+t)
    (h₂ : t^2 ≤ t*(‖gaps k (t • v) x x'‖^2-(side k)^2))
    (hu : ‖v‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1) (hx' : ‖x'‖=1) (hy' : ‖y'‖=1)
    (hc : 2*(‖gaps k (t • v) v v‖-⟪v,gaps k (t • v) v v⟫) ≤ t^4)
    (hc' : 2*(‖gaps k (t • v) (-v) (-v)‖-⟪-v,gaps k (t • v) (-v) (-v)⟫) ≤ t^4)
    (hm : 2*(‖gaps k (t • v) x x'‖-⟪x,gaps k (t • v) x x'⟫) ≤ t^4)
    (hn : 2*(‖gaps k (t • v) y y'‖-⟪y,gaps k (t • v) y y'⟫) ≤ t^4)
    (hm' : 2*(‖gaps k (t • v) x' x‖-⟪x',gaps k (t • v) x' x⟫) ≤ t^4)
    (hn' : 2*(‖gaps k (t • v) y' y‖-⟪y',gaps k (t • v) y' y⟫) ≤ t^4) :
    ∃ u : Index → E, (∀ i, ‖u i‖ = 1) ∧ ‖row k u 0‖ = 1+t ∧
        t^2 ≤ t*(‖row k u 2‖^2-(side k)^2) ∧ repeatCost k u ≤ 8*t^4 ∧ ‖drift k u‖ = |t| := by
  let u := make v x y x' y'
  have hv : ‖-v‖ = 1 := (norm_neg _).trans hu
  refine ⟨u,?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> first | exact hu | exact hv | exact hx | exact hy | exact hx' | exact hy'
  · unfold row u
    rw [hg]
    exact h₀
  · unfold row u
    rw [hg]
    exact h₂
  · have hh (i : Index) : 2*(‖row k u i‖-⟪u i,row k u i⟫) ≤ t^4 := by
      unfold row u
      rw [hg]
      fin_cases i <;> first | exact hc | exact hc' | exact hm | exact hn | exact hm' | exact hn'
    refine (sum_le_sum (s := univ) (fun i _ => hh i)).trans ?_
    simp [Index]
  · unfold u
    rw [hg,norm_smul,Real.norm_eq_abs,hu,mul_one]


end Quartic

open Quartic in
/-- The same repeated star forces fourth-order accuracy near both
unscaled squared radii, 1 and the square of the side. -/
theorem quartic_witness {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : ⟪v,w⟫ = 0) {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : |t| ≤ 1/4) :
    ∃ u : Index → E, (∀ i, ‖u i‖ = 1) ∧ ‖row k u 0‖ = 1+t ∧
        t^2 ≤ t*(‖row k u 2‖^2-(side k)^2) ∧ repeatCost k u ≤ 8*t^4 ∧ ‖drift k u‖ = |t| := by
  obtain ⟨s,p,z,l,hsp,hp,hp',hs,hc,hz,hzt,hl,hl'⟩ := parameters hk ht
  let e := s • v + (-p) • w
  let f := p • v + s • w
  let e' := s • v + (-p) • (-w)
  let f' := p • v + s • (-w)
  obtain ⟨he,hf,hef,hg⟩ := rotate hv hw hvw hsp
  obtain ⟨he',hf',hef',hg'⟩ := rotate hv (show ‖-w‖=1 by rw [norm_neg,hw])
    (show ⟪v,-w⟫=0 by rw [inner_neg_right,hvw,neg_zero]) hsp
  have ha : |l| ≤ 1 := abs_le.mpr ⟨by linarith,hl'⟩
  have ha' : |-l| ≤ 1 := by rwa [abs_neg]
  have hz' : z^2+(-l)^2=1 := by rwa [neg_sq]
  have hm := tilted he hf hef hk hp hp' ht ha hz hzt hs
  have hn := tilted he' hf' hef' hk hp hp' ht ha hz hzt hs
  have hm' := tilted he hf hef hk hp hp' ht ha' hz' hzt hs
  have hn' := tilted he' hf' hef' hk hp hp' ht ha' hz' hzt hs
  dsimp only at hm hn hm' hn'
  rw [← hg] at hm
  rw [← hg'] at hn
  rw [← hg,neg_neg] at hm'
  rw [← hg',neg_neg] at hn'
  have h₀ := ax k hv ht
  have h₁ := ax k (show ‖-v‖=1 by rw [norm_neg,hv]) (show |-t| ≤ 1/4 by rwa [abs_neg])
  dsimp only at h₁
  rw [neg_smul,smul_neg,neg_neg,show (-t)^4=t^4 by ring] at h₁
  refine assembly k v (z • e+l • f) (z • e'+l • f') (z • e+(-l) • f)
    (z • e'+(-l) • f') ?_ h₀.1 (hm.2.2 hl) hv hm.1 hn.1 hm'.1 hn'.1 h₀.2 h₁.2
    hm.2.1 hn.2.1 hm'.2.1 hn'.2.1
  unfold drift
  rw [total]
  unfold e f e' f'
  calc
    _ = (4*common k*z*s) • v := by module
    _ = _ := by rw [hc]

/-- Even cubic errors measured at the two unscaled stationary radii
can simultaneously exceed any multiple of the cost. Both radii are
within the prescribed tolerance of their respective nodes. -/
theorem quartic_obstruction {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : ⟪v,w⟫ = 0) {k : ℕ} (hk : 1 ≤ k)
    {δ C : ℝ} (hd : 0 < δ) (hC : 0 ≤ C) :
    ∃ u : Index → E, (∀ i, ‖u i‖ = 1) ∧
        ∀ i ∈ ({(0:Index), 2} : Finset Index),
          let b := if i=0 then (1:ℝ) else side k
          b < ‖row k u i‖ ∧ ‖row k u i‖ < b+δ ∧
          C*repeatCost k u < (‖row k u i‖^2-b^2)^3 := by
  let t := min (δ/2) (1/(8*C+4))
  have ht : 0 < t := by unfold t; positivity
  have ht₁ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hh : t*(8*C+4) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have ht₂ : |t| ≤ 1/4 := by rw [abs_of_pos ht]; nlinarith
  obtain ⟨u,hu,h₀,h₂,hcost,hdrift⟩ := quartic_witness hv hw hvw hk ht₂
  have he : C*repeatCost k u < t^3 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hcost hC) ?_
    have h : 8*C*t < 1 := by linarith
    nlinarith only [mul_lt_mul_of_pos_right h (pow_pos ht 3)]
  have hb : t ≤ ‖row k u 2‖^2-(side k)^2 := by
    rw [sq t] at h₂
    exact le_of_mul_le_mul_left h₂ ht
  have ha := side_pos k
  have hp : side k < ‖row k u 2‖ := by nlinarith [norm_nonneg (row k u 2)]
  have hupp : ‖row k u 2‖ ≤ side k+t := by
    unfold row
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    rw [hdrift,abs_of_pos ht,norm_smul,norm_smul,hu,hu,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)+1),
      abs_of_nonneg (Nat.cast_nonneg k)]
    unfold side
    linarith
  refine ⟨u,hu,?_⟩
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl
  · simp only [ite_true,h₀]
    exact ⟨by linarith, by linarith,
      he.trans_le (pow_le_pow_left₀ ht.le (by nlinarith) 3)⟩
  · simp only [show (2:Index) ≠ 0 by decide,ite_false]
    exact ⟨hp,by linarith,he.trans_le (pow_le_pow_left₀ ht.le hb 3)⟩

end Mettapedia.QuantumTheory.YangMills.CenteredStar
