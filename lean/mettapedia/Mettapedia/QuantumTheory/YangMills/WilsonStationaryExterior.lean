import Mettapedia.QuantumTheory.YangMills.WilsonExterior

/-!
# Rigidity of an exponentially localized Wilson exterior

We use the exact stationary equation with parallel transport on incoming
squares. The ordered cube identity has a quadratic error upon passing
to imaginary parts. Its combination with stationarity bounds the ordinary
Laplacian, to which the exterior decay theorem applies.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Finset Filter Real
open scoped Quaternion Topology InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonStationaryExterior

open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates SU2WilsonBlockIntegration WilsonBianchi
open Mettapedia.Analysis.ExteriorDifference (laplacian transverse)
abbrev Site := ℤ × (Fin 3 → ℤ)
abbrev Field := Site → Fin 4 → SU2

def e : Fin 4 → Site := Fin.cases (1,0) fun i => (0,Pi.single i 1)

def face (U : Field) (x : Site) (i j : Fin 4) :=
  U x i * U (x+e i) j * (U (x+e j) i)⁻¹ * (U x j)⁻¹

def chord (g : SU2) := ‖quaternion g - 1‖
def imag (g : SU2) := skew (quaternion g)
def color (U : Field) (x : Site) (i j : Fin 4) := imag (face U x i j)
def carry (g u : SU2) := g*u*g⁻¹

/-- Incoming plaquettes are based one step behind the varied link. -/
def Stationary (U : Field) (x : Site) (i : Fin 4) :=
  (∑ j, (color U x i j -
    imag (carry (U (x-e j) j)⁻¹ (face U (x-e j) i j)))) = 0

def cube (U : Field) (x : Site) (i j k : Fin 4) : Fin 6 → SU2 :=
  ![face U x i j,
    carry (U x j) (face U (x+e j) i k),
    face U x j k,
    (carry (U x k) (face U (x+e k) i j))⁻¹,
    (face U x i k)⁻¹,
    (carry (U x i) (face U (x+e i) j k))⁻¹]

theorem cube_prod (U : Field) (x : Site) (i j k : Fin 4) :
    (List.ofFn (cube U x i j k)).prod = 1 := by
  simp only [cube,List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,
    Matrix.cons_val_zero,Matrix.cons_val_succ,face,carry,add_right_comm x (e i) (e j),
    add_right_comm x (e i) (e k),add_right_comm x (e j) (e k)]
  group

lemma face_self (U : Field) (x : Site) (i : Fin 4) : face U x i i = 1 := by
  unfold face
  group

lemma face_flip (U : Field) (x : Site) (i j : Fin 4) :
    face U x j i = (face U x i j)⁻¹ := by
  unfold face
  group

lemma chord_sq (g : SU2) : chord g ^ 2 = 2 * potential g :=
  norm_quaternion_sub_one_sq g

lemma chord_nonneg (g : SU2) : 0 ≤ chord g := norm_nonneg _

lemma chord_inv (g : SU2) : chord g⁻¹ = chord g :=
  (sq_eq_sq₀ (chord_nonneg _) (chord_nonneg _)).mp (by rw [chord_sq,chord_sq,potential_inverse])

lemma chord_carry (g u : SU2) : chord (carry g u) = chord u :=
  (sq_eq_sq₀ (chord_nonneg _) (chord_nonneg _)).mp
    (by rw [chord_sq,chord_sq,carry,potential_conjugate])

lemma chord_mul (g u : SU2) : chord (g*u) ≤ chord g + chord u := by
  simpa only [chord,List.prod_cons,List.prod_nil,mul_one,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero] using norm_product_sub_one_le [g,u]

lemma imag_inv (g : SU2) : imag g⁻¹ = -imag g := by
  rw [imag,imag,SU2WilsonAveragedLinearization.quaternion_inv_star,skew,skew,
    star_star,← neg_sub,smul_neg]

lemma imag_norm_carry (g u : SU2) : ‖imag (carry g u)‖ = ‖imag u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),imag,imag,
    norm_skew_potential,norm_skew_potential,carry,potential_conjugate]

lemma carry_defect (g u : SU2) :
    ‖imag (carry g u) - imag u‖ ≤ 2 * chord g * chord u := by
  have he : quaternion (carry g u) - quaternion u =
      ((quaternion g - 1) * (quaternion u - 1) -
        (quaternion u - 1) * (quaternion g - 1)) * quaternion g⁻¹ := by
    have hg : quaternion g * quaternion g⁻¹ = 1 := by rw [← quaternion_mul,mul_inv_cancel,quaternion_one]
    rw [carry,quaternion_mul,quaternion_mul]
    rw [show (quaternion g-1)*(quaternion u-1)-(quaternion u-1)*(quaternion g-1) =
      quaternion g * quaternion u - quaternion u * quaternion g by noncomm_ring,
      sub_mul,mul_assoc (quaternion u),hg,mul_one]
  rw [show imag (carry g u) - imag u =
    skew (quaternion (carry g u)-quaternion u) by
      unfold imag skew
      rw [star_sub,← smul_sub]
      congr 1
      abel]
  refine (norm_skew_le _).trans ?_
  rw [he,norm_mul,norm_quaternion,mul_one]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  unfold chord
  exact le_of_eq (by ring)

def delta (j : Fin 4) (f : Site → ℍ) (x : Site) := f (x+e j) - f x
def back (j : Fin 4) (f : Site → ℍ) (x : Site) := f x - f (x-e j)

def div (F : Site → Fin 4 → Fin 4 → ℍ) (i : Fin 4) (x : Site) :=
  ∑ j, back j (fun y => F y i j) x

def curl (F : Site → Fin 4 → Fin 4 → ℍ) (i j k : Fin 4) (x : Site) :=
  delta j (fun y => F y i k) x - delta k (fun y => F y i j) x -
    delta i (fun y => F y j k) x

def lap (f : Site → ℍ) (x : Site) := ∑ k, (f x + f x - f (x+e k) - f (x-e k))

lemma hodge (F : Site → Fin 4 → Fin 4 → ℍ) (i j : Fin 4) (x : Site) :
    lap (fun y => F y i j) x =
      (∑ k, back k (curl F i j k) x) - delta j (div F i) x + delta i (div F j) x := by
  unfold lap curl delta div back
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  dsimp only
  rw [show x-e k+e j = x+e j-e k by abel,
      show x-e k+e i = x+e i-e k by abel,sub_add_cancel]
  abel

lemma div_estimate (U : Field) (i : Fin 4) (x : Site) (hs : Stationary U x i)
    {b H : ℝ} (hb : 0 ≤ b)
    (hu : ∀ j, chord (U (x-e j) j) ≤ b)
    (hf : ∀ j, chord (face U (x-e j) i j) ≤ H) :
    ‖div (color U) i x‖ ≤ 8*b*H := by
  let v (j : Fin 4) := imag (carry (U (x-e j) j)⁻¹ (face U (x-e j) i j)) -
    color U (x-e j) i j
  have he : div (color U) i x = ∑ j, v j := by
    conv_lhs => rw [← sub_zero (div _ _ _),← hs]
    unfold div back
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    unfold v
    abel
  have ha (j : Fin 4) : ‖v j‖ ≤ 2*b*H := by
    refine (carry_defect _ _).trans ?_
    rw [chord_inv]
    exact mul_le_mul (by linarith only [hu j]) (hf j) (chord_nonneg _) (by positivity)
  rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul univ _ _ (fun j _ => ha j)).trans ?_)
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

lemma curl_estimate (U : Field) (i j k : Fin 4) (x : Site)
    {b h H : ℝ} (hb : 0 ≤ b) (hu : ∀ a, chord (U x a) ≤ b)
    (hf : ∀ a, chord (cube U x i j k a) ≤ h)
    (hg : ∀ a, chord (cube U x i j k a) ≤ H) :
    ‖curl (color U) i j k x‖ ≤ (18*h+6*b)*H := by
  let C := cube U x i j k
  have hp (a : Fin 6) : potential (C a) ≤ h*H/2 := by
    have hu' := mul_le_mul (hf a) (hg a) (chord_nonneg _) ((chord_nonneg _).trans (hf a))
    linarith only [hu',chord_sq (C a)]
  have he : ‖∑ a, imag (C a)‖ ≤ 18*h*H := by
    refine (skew_face_sum_le C (cube_prod U x i j k)).trans ?_
    have ht := sum_le_card_nsmul univ _ _ (fun a _ => hp a)
    rw [card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
    push_cast at ht
    linarith only [ht]
  let r (a d f : Fin 4) :=
    imag (carry (U x a) (face U (x+e a) d f)) - color U (x+e a) d f
  have hr (a d f : Fin 4) (ha : chord (face U (x+e a) d f) ≤ H) :
      ‖r a d f‖ ≤ 2*b*H :=
    (carry_defect _ _).trans (mul_le_mul (by linarith only [hu a]) ha
      (chord_nonneg _) (by positivity))
  have h₁ := hr j i k (by simpa [cube,chord_carry] using hg 1)
  have h₂ := hr k i j (by simpa [cube,chord_inv,chord_carry] using hg 3)
  have h₃ := hr i j k (by simpa [cube,chord_inv,chord_carry] using hg 5)
  rw [show curl (color U) i j k x =
       (∑ a, imag (C a)) - r j i k + r k i j + r i j k by
    simp [C,cube,Fin.sum_univ_succ,curl,delta,r,color,imag_inv]
    abel]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) h₃).trans ?_)
  refine (add_le_add_left (add_le_add (norm_sub_le _ _) h₂) _).trans ?_
  linarith only [he,h₁]

def height (x : Site) : ℝ := x.1 + ∑ j, |(x.2 j : ℝ)|

lemma height_add (x : Site) (i : Fin 4) :
    height x - 1 ≤ height (x+e i) ∧ height (x+e i) ≤ height x + 1 := by
  cases i using Fin.cases with
  | zero =>
    simp [height,e]
    constructor <;> linarith
  | succ i =>
    have h : ∑ j, |((x.2 j + (Pi.single i 1 : Fin 3 → ℤ) j : ℤ) : ℝ)| =
        |(x.2 i:ℝ)+1| + ∑ j ∈ univ.erase i, |(x.2 j:ℝ)| := by
      rw [← add_sum_erase _ _ (mem_univ i)]
      congr 1
      · simp
      · refine sum_congr rfl fun j hj => ?_
        simp [Pi.single_eq_of_ne (mem_erase.mp hj).1]
    simp only [height,Prod.fst_add,Prod.snd_add,e,Fin.cases_succ,add_zero,Pi.add_apply,h]
    rw [← add_sum_erase univ (fun j => |(x.2 j : ℝ)|) (mem_univ i)]
    have ha := abs_sub_abs_le_abs_sub (x.2 i+1:ℝ) (x.2 i:ℝ)
    have hb := abs_sub_abs_le_abs_sub (x.2 i:ℝ) (x.2 i+1:ℝ)
    rw [add_sub_cancel_left,abs_one] at ha
    rw [sub_add_cancel_left,abs_neg,abs_one] at hb
    constructor <;> linarith only [ha,hb]

lemma height_sub (x : Site) (i : Fin 4) :
    height x - 1 ≤ height (x-e i) := by
  have ha := (height_add (x-e i) i).2
  rw [sub_add_cancel] at ha
  linarith

lemma level (i : Fin 4) : 0 ≤ (e i).1 ∧ (e i).1 ≤ 1 := by
  cases i using Fin.cases <;> simp [e]

lemma face_le (U : Field) (x : Site) (i j : Fin 4) {b : ℝ}
    (hu : ∀ a, chord (U x a) ≤ b)
    (hv : ∀ a d, chord (U (x+e a) d) ≤ b) :
    chord (face U x i j) ≤ 4*b := by
  unfold face
  refine (chord_mul _ _).trans ((add_le_add (chord_mul _ _) (chord_inv _).le).trans ?_)
  rw [chord_inv]
  linarith only [chord_mul (U x i) (U (x+e i) j),hu i,hu j,hv i j,hv j i]

/-- At the center x only the link bounds at distance at most three enter.
No regularity is required behind the first layer. -/
theorem lap_estimate (U : Field) (x : Site) (i j : Fin 4)
    {b H : ℝ} (hb : 0 ≤ b)
    (hs : ∀ z : Site, x.1 ≤ z.1 → ∀ a, Stationary U z a)
    (hu : ∀ z : Site, x.1-1 ≤ z.1 → height x - 3 ≤ height z → ∀ a, chord (U z a) ≤ b)
    (hf : ∀ z : Site, x.1-1 ≤ z.1 → ∀ a d, chord (face U z a d) ≤ H) :
    ‖lap (fun y => color U y i j) x‖ ≤ 656*b*H := by
  have hd (z : Site) (hz : x.1 ≤ z.1) (hr : height x - 1 ≤ height z) (a : Fin 4) :
      ‖div (color U) a z‖ ≤ 8*b*H := by
    refine div_estimate U a z (hs z hz a) hb (fun d => hu _ ?_ ?_ _) (fun d => hf _ ?_ _ _)
    · rw [Prod.fst_sub]; have := level d; omega
    · linarith only [hr,height_sub z d]
    · rw [Prod.fst_sub]; have := level d; omega
  have hc (z : Site) (hz : x.1-1 ≤ z.1) (hr : height x - 1 ≤ height z) (k : Fin 4) :
      ‖curl (color U) i j k z‖ ≤ 78*b*H := by
    have hu' (w : Site) (hw : x.1-1 ≤ w.1) (ht : height x - 2 ≤ height w) (a d : Fin 4) :
        chord (face U w a d) ≤ 4*b := by
      refine face_le U w a d (hu _ hw (by linarith only [ht])) (fun s => hu _ ?_ ?_)
      · rw [Prod.fst_add]; have := level s; omega
      · linarith only [ht,(height_add w s).1]
    have ha (a : Fin 4) : x.1-1 ≤ (z+e a).1 := by rw [Prod.fst_add]; have := level a; omega
    have hl (a : Fin 4) : height x - 2 ≤ height (z+e a) := by
      linarith only [hr,(height_add z a).1]
    have hr' : height x - 2 ≤ height z := by linarith only [hr]
    have h' {t : ℝ} (h₀ : ∀ a d, chord (face U z a d) ≤ t)
        (h₁ : ∀ s a d, chord (face U (z+e s) a d) ≤ t)
        (a : Fin 6) : chord (cube U z i j k a) ≤ t := by
      fin_cases a <;> simp [cube,chord_carry,chord_inv,h₀,h₁]
    refine (curl_estimate U i j k z hb (hu _ hz (by linarith only [hr]))
      (h' (hu' z hz hr') (fun a => hu' _ (ha a) (hl a)))
      (h' (hf _ hz) (fun a => hf _ (ha a)))).trans_eq (by ring)
  have he (k : Fin 4) : ‖back k (curl (color U) i j k) x‖ ≤ 156*b*H := by
    refine (norm_sub_le _ _).trans ?_
    have ma : x.1-1 ≤ (x-e k).1 := by rw [Prod.fst_sub]; have := level k; omega
    linarith only [hc x (by omega) (by linarith) k,hc (x-e k) ma (height_sub x k) k]
  have hg (a d : Fin 4) : ‖delta a (div (color U) d) x‖ ≤ 16*b*H := by
    refine (norm_sub_le _ _).trans ?_
    have ma : x.1 ≤ (x+e a).1 := by rw [Prod.fst_add]; have := level a; omega
    linarith only [hd x le_rfl (by linarith) d,hd (x+e a) ma (height_add x a).1 d]
  rw [hodge]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) (hg i j)).trans ?_)
  refine (add_le_add_left (add_le_add (norm_sum_le _ _) (hg j i)) _).trans ?_
  have hw := sum_le_card_nsmul univ _ _ (fun k _ => he k)
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul] at hw
  push_cast at hw
  linarith only [hw]

lemma chord_one : chord 1 = 0 := by simp [chord,quaternion_one]

lemma chord_imag (q : SU2) (hq : chord q ≤ 1) : chord q ≤ 2*‖imag q‖ :=
  WilsonExterior.chord_le_skew q _ (by norm_num) (by
    nlinarith only [chord_sq q, sq_le_sq₀ (chord_nonneg q) (by norm_num : (0:ℝ) ≤ 1) |>.mpr hq])

/-- A crossing face is estimated at the link on the next layer. -/
lemma cross_bound (U : Field) (x : Site) (i : Fin 4)
    {H : ℝ} (hn : 0 ≤ H) (h : chord (face U x i 0) ≤ 1)
    (hs : Stationary U (x+e 0) i)
    (hf : ∀ z : Site, x.1 < z.1 → ∀ a d, chord (face U z a d) ≤ H) :
    chord (face U x i 0) ≤ 10*H := by
  cases i using Fin.cases with
  | zero => rw [face_self,chord_one]; positivity
  | succ i =>
    let y := x+e 0
    have hy : x.1 < y.1 := by simp [y,e]
    let t (j : Fin 3) := color U y i.succ j.succ -
      imag (carry (U (y-e j.succ) j.succ)⁻¹ (face U (y-e j.succ) i.succ j.succ))
    have ht (j : Fin 3) : ‖t j‖ ≤ 2*H := by
      refine (norm_sub_le _ _).trans ?_
      rw [imag_norm_carry,two_mul]
      have hz : x.1 < (y-e j.succ).1 := by simp [e,hy]
      exact add_le_add ((WilsonExterior.skew_le_chord _).trans (hf _ hy _ _))
        ((WilsonExterior.skew_le_chord _).trans (hf _ hz _ _))
    have ht₀ : t i = 0 := by simp [t,color,face_self,carry]
    have ht' : ‖∑ j, t j‖ ≤ 4*H := by
      rw [← add_sum_erase _ _ (mem_univ i),ht₀,zero_add]
      refine (norm_sum_le _ _).trans ?_
      have hw := sum_le_card_nsmul (univ.erase i) _ _ (fun j _ => ht j)
      rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,nsmul_eq_mul] at hw
      exact hw.trans_eq (by norm_num; ring)
    unfold Stationary at hs
    rw [Fin.sum_univ_succ,add_sub_cancel_right] at hs
    change color U y i.succ 0 - imag (carry (U x 0)⁻¹ (face U x i.succ 0)) +
      ∑ j, t j = 0 at hs
    have he : imag (carry (U x 0)⁻¹ (face U x i.succ 0)) = color U y i.succ 0 + ∑ j, t j := by
      rw [← sub_eq_zero]; rw [← neg_eq_zero,← hs]; abel
    refine (chord_imag _ h).trans ?_
    rw [← imag_norm_carry (U x 0)⁻¹,he]
    have hv : ‖color U y i.succ 0‖ ≤ H :=
      (WilsonExterior.skew_le_chord _).trans (hf _ hy _ _)
    linarith only [norm_add_le (color U y i.succ 0) (∑ j, t j),hv,ht']

lemma cell_bound (U : Field) (x : Site) (i j : Fin 4)
    {H : ℝ} (hn : 0 ≤ H)
    (h : ∀ z : Site, x.1 ≤ z.1 → ∀ a, chord (face U z a 0) ≤ 1)
    (hs : ∀ z : Site, x.1 < z.1 → ∀ a, Stationary U z a)
    (hf : ∀ z : Site, x.1 < z.1 → ∀ a d, chord (face U z a d) ≤ H) :
    chord (face U x i j) ≤ 41*H := by
  have hc (z : Site) (hz : x.1 ≤ z.1) (a : Fin 4) :
      chord (face U z a 0) ≤ 10*H := by
    refine cross_bound U z a hn (h _ hz _) (hs _ ?_ _) (fun y hy => hf _ (hz.trans_lt hy))
    simp [e]; omega
  have hu := cube_prod U x i j 0
  simp only [cube,List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one,
    Matrix.cons_val_zero,Matrix.cons_val_succ] at hu
  rw [eq_inv_of_mul_eq_one_left hu,chord_inv]
  refine (chord_mul _ _).trans ((add_le_add le_rfl (chord_mul _ _)).trans ?_)
  refine (add_le_add le_rfl (add_le_add le_rfl (chord_mul _ _))).trans ?_
  refine (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (chord_mul _ _)))).trans ?_
  simp only [chord_inv,chord_carry]
  have hi (a : Fin 4) : x.1 ≤ (x+e a).1 := by rw [Prod.fst_add]; have := level a; omega
  have hl : x.1 < (x+e 0).1 := by simp [e]
  linarith only [hf _ hl i j,hc _ (hi j) i,hc _ le_rfl j,hc _ le_rfl i,hc _ (hi i) j]

def tailHeight (U : Field) (n : ℕ) :=
  ⨆ p : {x : Site // n ≤ x.1} × Fin 4 × Fin 4, chord (face U p.1.1 p.2.1 p.2.2)

lemma tail_le (U : Field) (n : ℕ) {b : ℝ}
    (h : ∀ z : Site, n ≤ z.1 → ∀ a d, chord (face U z a d) ≤ b) :
    tailHeight U n ≤ b := by
  let : Nonempty {x : Site // n ≤ x.1} := ⟨⟨(n,0),le_rfl⟩⟩
  exact ciSup_le fun p => h p.1.1 p.1.2 _ _

lemma le_tail (U : Field) (n : ℕ) (x : Site) (hx : n ≤ x.1) (i j : Fin 4) :
    chord (face U x i j) ≤ tailHeight U n := by
  unfold tailHeight
  refine le_ciSup (f := fun p : {x : Site // n ≤ x.1} × Fin 4 × Fin 4 =>
    chord (face U p.1.1 p.2.1 p.2.2)) ?_ (⟨x,hx⟩,i,j)
  refine ⟨2,fun _ ⟨p,hp⟩ => hp ▸ ?_⟩
  refine (norm_sub_le _ _).trans ?_
  rw [norm_quaternion,norm_one]
  norm_num

lemma tail_nonneg (U : Field) (n : ℕ) : 0 ≤ tailHeight U n :=
  (chord_nonneg _).trans (le_tail U n (n,0) le_rfl 0 0)

abbrev Axis := {L : ℍ →L[ℝ] ℝ // ‖L‖ ≤ 1}
abbrev Index := Axis × Fin 4 × Fin 4

def eval (a : Axis) (f : Site → ℍ) (n : ℕ) (v : Fin 3 → ℤ) : ℂ :=
  a.1 (f (n,v))

lemma eval_le (a : Axis) (x : ℍ) : ‖(a.1 x : ℂ)‖ ≤ ‖x‖ := by
  rw [Complex.norm_real]
  exact (a.1.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) a.2)

lemma dual_le (x : ℍ) {b : ℝ} (hb : 0 ≤ b) (h : ∀ a : Axis, ‖(a.1 x : ℂ)‖ ≤ b) :
    ‖x‖ ≤ b := by
  by_cases hx : ‖x‖ = 0
  · exact hx ▸ hb
  obtain ⟨L,hL,hx'⟩ := exists_dual_vector ℝ x hx
  have ha := h ⟨L,hL.le⟩
  simpa [Complex.norm_real,hx'] using ha

lemma eval_lap (a : Axis) (f : Site → ℍ) (n : ℕ) (v : Fin 3 → ℤ) :
    laplacian (eval a f) n v = (a.1 (lap f (n+1,v)) : ℂ) := by
  simp only [laplacian,eval,transverse,lap,Fin.sum_univ_succ,e,Fin.cases_zero,
    Fin.cases_succ,Prod.mk_add_mk,Prod.mk_sub_mk,add_zero,sub_zero,add_sub_cancel_right,
    map_add,map_sub,Complex.ofReal_add,Complex.ofReal_sub,Nat.cast_succ,univ_eq_empty,sum_empty]
  ring

def observe (U : Field) (i : Index) := eval i.1 (fun z => color U z i.2.1 i.2.2)

lemma tail_control (U : Field) (n : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (hd : ∀ z : Site, 0 ≤ z.1 → ∀ i j, chord (face U z i j) ≤ 1)
    (ho : ∀ i m v, n ≤ m → ‖observe U i m v‖ ≤ b) :
    tailHeight U n ≤ 2*b := by
  refine tail_le U n fun z hz i j => (chord_imag _ (hd _ (by omega) _ _)).trans ?_
  refine mul_le_mul_of_nonneg_left (dual_le _ hb fun a => ?_) (by norm_num)
  have he := ho (a,i,j) z.1.toNat z.2 (by omega)
  simpa only [observe,eval,Int.toNat_of_nonneg (by omega : 0 ≤ z.1),Prod.mk.eta,color] using he

/-- A stationary Wilson field beyond the zeroth layer in a gauge with
small, exponentially localized links has exactly trivial curvature on
the entire closed half space. The equation is only imposed on the
strict interior. The links behind the zeroth layer are arbitrary. -/
theorem flat_of_stationary (U : Field) {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    (hu : ∀ z : Site, 0 ≤ z.1 → ∀ i, chord (U z i) ≤ 1/4)
    (hl : ∀ z : Site, 0 ≤ z.1 → ∀ i, chord (U z i) ≤ A*Real.exp (-c * height z))
    (hs : ∀ z : Site, 0 < z.1 → ∀ i, Stationary U z i)
    (z : Site) (hz : 0 ≤ z.1) (i j : Fin 4) :
    face U z i j = 1 := by
  let B := A*Real.exp (3*c)
  have hB : 0 ≤ B := by unfold B; positivity
  have hd (x : Site) (hx : 0 ≤ x.1) (a d : Fin 4) : chord (face U x a d) ≤ 1 := by
    refine (face_le U x a d (hu x hx) (fun k => hu (x+e k) ?_)).trans (by norm_num)
    rw [Prod.fst_add]; have := level k; omega
  have h (x w : Site) (hw : 0 ≤ w.1) (hm : height x-3 ≤ height w) (a : Fin 4) :
      chord (U w a) ≤ B*Real.exp (-c * height x) := by
    refine (hl _ hw _).trans ?_
    unfold B
    rw [mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hc,hm])) hA
  have ha (n : ℕ) (v : Fin 3 → ℤ) :
      height (n,v) = n + ∑ j, |(v j : ℝ)| := by simp [height]
  have hb (n : ℕ) (v : Fin 3 → ℤ) :
      height (n,v) ≤ height (n+1,v) := by simp [height]
  have hm (p : Index) (n : ℕ) (v : Fin 3 → ℤ) :
      ‖observe U p n v‖ ≤ 656*B*Real.exp (-c * (n + ∑ j, |(v j : ℝ)|)) := by
    rw [← ha]
    refine (eval_le _ _).trans ((WilsonExterior.skew_le_chord _).trans ?_)
    let x : Site := (n,v)
    have hx : 0 ≤ x.1 := by simp [x]
    have hv (k : Fin 4) : 0 ≤ (x+e k).1 := by rw [Prod.fst_add]; have := level k; omega
    refine (face_le U x p.2.1 p.2.2 (h x x hx (by linarith))
      (fun k => h x (x+e k) (hv k) (by linarith only [(height_add x k).1]))).trans ?_
    change 4*(B*Real.exp (-c * height x)) ≤ _
    rw [mul_assoc (656:ℝ)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have he (p : Index) (n : ℕ) (v : Fin 3 → ℤ) :
      ‖laplacian (observe U p) n v‖ ≤
        656*B*Real.exp (-c * (n + ∑ j, |(v j : ℝ)|)) * tailHeight U (n-0) := by
    rw [observe,eval_lap,← ha,Nat.sub_zero,mul_assoc (656:ℝ)]
    refine (eval_le _ _).trans (lap_estimate U _ _ _ (by positivity) ?_ ?_ ?_)
    · intro w hw
      simp only at hw
      exact hs w (by omega)
    · intro w hw ht
      simp only at hw
      exact h (n,v) w (by omega) (by linarith only [ht,hb n v])
    · intro w hw
      simp only at hw
      exact le_tail U _ w (by omega)
  have hh (n : ℕ) (_ : n ≥ 0) : tailHeight U n ≤ 41*tailHeight U (n+1) := by
    refine tail_le U n fun x hx a d =>
      cell_bound U x a d (tail_nonneg U _) (fun w hw r => hd _ (by omega) _ _)
        (fun w hw => hs w (by omega)) (fun w hw => le_tail _ _ _ (by omega))
  have hz' := WilsonExterior.exterior_flat (observe U) (tailHeight U)
    hc (by positivity : 0 ≤ 656*B) (by norm_num : (0:ℝ) ≤ 2)
    hm (fun n _ h' => tail_control U n h' hd) 0 he (tail_nonneg U) 0 hh 0 le_rfl
  have ht := le_tail U 0 z (by simpa using hz) i j
  rw [hz',chord] at ht
  have ht := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ht (norm_nonneg _)))
  exact quaternion_injective (ht.trans quaternion_one.symm)

open SU2WilsonBlockIntegration.Thermal

def rotate (U : Field) (x : Site) (i : Fin 4) (g : SU2) : Field :=
  fun y j => if y = x ∧ j = i then g * U y j else U y j

/-- All six plaquettes in which a fixed link occurs. -/
def around (U : Field) (x : Site) (i : Fin 4) : ℝ :=
  ∑ j ∈ univ.erase i, (potential (face U x i j) + potential (face U (x-e j) i j))

lemma step_ne_zero (j : Fin 4) : e j ≠ 0 := by
  cases j using Fin.cases with
  | zero => simp [e]
  | succ a =>
    intro h
    have := congrArg (fun x : Site => x.2 a) h
    simp [e] at this

lemma around_rotate (U : Field) (x : Site) (i : Fin 4) (g : SU2) :
    around (rotate U x i g) x i =
    ∑ j ∈ univ.erase i, (potential (g * face U x i j) +
      potential (g * (carry (U (x-e j) j)⁻¹ (face U (x-e j) i j))⁻¹)) := by
  refine sum_congr rfl fun j hj => ?_
  have hji := (mem_erase.mp hj).1
  have ha : x+e j ≠ x := by simp [step_ne_zero]
  have hb : x-e j ≠ x := by simp [step_ne_zero]
  refine congrArg₂ (fun x y : ℝ => x + y) ?_ ?_
  · refine congrArg potential ?_
    simp [face,rotate,ha,hji,mul_assoc]
  · rw [← potential_inverse (g * _),← potential_conjugate (U (x-e j) j) ((g * _)⁻¹)]
    refine congrArg potential ?_
    simp only [face,rotate,carry,sub_add_cancel,hji,hb,and_false,false_and,and_self,
      ite_false,ite_true]
    group

lemma rotate_derivative (k : Fin 3) (q : SU2) :
    HasDerivAt (fun t => potential (axis k t * q)) (-component k q) 0 := by
  simp only [potential_eq,scalar_axis]
  simpa using! (hasDerivAt_const (0:ℝ) (1:ℝ)).sub
    (((Real.hasDerivAt_cos 0).mul_const (scalar q)).add
      ((Real.hasDerivAt_sin 0).mul_const (component k q)))

lemma imag_components (q : SU2) :
    imag q = ⟨0,-component 2 q,-component 1 q,-component 0 q⟩ := by
  ext <;> simp [imag,skew,quaternion,component] <;> ring

lemma skew_sum_zero {α : Type*} (s : Finset α) (q r : α → SU2)
    (hs : ∀ k, (∑ j ∈ s, (-component k (q j) + -component k (r j))) = 0) :
    (∑ j ∈ s, (imag (q j) + imag (r j))) = 0 := by
  have he (t : Finset α) : (∑ j ∈ t, (imag (q j) + imag (r j))) =
      ⟨0,∑ j ∈ t, (-component 2 (q j) + -component 2 (r j)),
        ∑ j ∈ t, (-component 1 (q j) + -component 1 (r j)),
        ∑ j ∈ t, (-component 0 (q j) + -component 0 (r j))⟩ := by
    classical
    induction t using Finset.induction_on with
    | empty => ext <;> simp
    | @insert j t hj ih =>
      rw [sum_insert hj,ih,imag_components,imag_components]
      ext <;> simp [hj]
  rw [he,hs,hs,hs]
  rfl

theorem stationary_of_local_min (U : Field) (x : Site) (i : Fin 4)
    (h : ∀ k, IsLocalMin (fun t => around (rotate U x i (axis k t)) x i) 0) :
    Stationary U x i := by
  unfold Stationary
  rw [← add_sum_erase _ _ (mem_univ i)]
  simp only [color,face_self,carry,inv_inv,mul_one,inv_mul_cancel,sub_self,zero_add]
  let r (j : Fin 4) := (carry (U (x-e j) j)⁻¹ (face U (x-e j) i j))⁻¹
  have hw (k : Fin 3) := h k
  simp_rw [around_rotate] at hw
  have h₀ (k : Fin 3) := (hw k).hasDerivAt_eq_zero (HasDerivAt.fun_sum
    (fun j (_ : j ∈ univ.erase i) => (rotate_derivative k (face U x i j)).add
      (rotate_derivative k (r j))))
  have he := skew_sum_zero (univ.erase i) (fun j => face U x i j) r h₀
  simpa only [r,imag_inv,← sub_eq_add_neg,carry,inv_inv] using he

/-- Even separate local minimization along each of three axes suffices. -/
theorem flat_of_local_min (U : Field) {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    (hu : ∀ z : Site, 0 ≤ z.1 → ∀ i, chord (U z i) ≤ 1/4)
    (hl : ∀ z : Site, 0 ≤ z.1 → ∀ i, chord (U z i) ≤ A*Real.exp (-c * height z))
    (hm : ∀ z : Site, 0 < z.1 → ∀ i k, IsLocalMin
      (fun t => around (rotate U z i (axis k t)) z i) 0)
    (z : Site) (hz : 0 ≤ z.1) (i j : Fin 4) :
    face U z i j = 1 :=
  flat_of_stationary U hA hc hu hl
    (fun x hx a => stationary_of_local_min U x a (hm x hx a)) z hz i j

end Mettapedia.QuantumTheory.YangMills.WilsonStationaryExterior
