import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSeams
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedEntropyLocality
import Mettapedia.QuantumTheory.YangMills.CalibrationSeparation
/-!
# Winding localization of the actual flat Wilson Gaussian entropy

The charged Gram matrix retains the finest Maxwell action once and every
intermediate soft mismatch in the actual normalized averaged Wilson history.
Compatible constant Cartan roots admit unit site phases away from movable
coordinate seams. These phases intertwine every actual row operator and give
local diagonal-unitary conjugacy of the complete Gram matrices.

On a coarse torus of side `L = n + 3`, the traces of the first `N` powers of
`I - M / A` agree with the identity background whenever `8 * N + 8 ≤ L`.
The cut is chosen separately for each closed-path base point. This proves
cancellation for the actual matrices, using their ancestor-cell range four;
it neither discards winding paths nor changes global holonomies.

For `α > 0` and fixed depth `j`, put `q = jointDecayFactor α j`,
`m = SU2WilsonAveragedPressure.noiseMultiplicity j`,
`η = -log(q)/8` and `C = 2*m/(q*(1-q))`.
The complete flat entropy coefficient `D = log(det M_b) - log(det M_1)` satisfies
`|D| ≤ C * L^4 * exp(-η*L)` for `8 ≤ L`. Both positive constants precede
volume and every compatible root family. They retain depth dependence.
Consequently `D` tends to zero with volume, even for volume-dependent roots.

The exact Haar free-energy limit identifies this `D` at each fixed finite
volume and depth first. No interchange of the volume and beta limits,
determinant sign, depth-uniform spatial rate, or nonlinear finite-beta
relative entropy estimate follows from the magnitude bound.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
noncomputable section
open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder Topology
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSeamLocality
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedSeams
open SU2WilsonAveragedEntropyLocality SU2WilsonAveragedResolvent
open SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory SU2WilsonAveragedCartanJets
open SU2WilsonAveragedGaussian SU2WilsonAveragedFourier WilsonBlockGauge WilsonMaxwellBlock
open SU2WilsonAveragedHaarFrames SU2WilsonAveragedAlias

/-- Half-period placement of a coordinate cut opposite a chosen coarse site. -/
def cutOffset (n : ℕ) : ℕ:=(n+3)/2

def distantCut (n : ℕ) (o : Site 4 n) : Site 4 n:=fun μ=>o μ+(cutOffset n+1:ℕ)

lemma distantCut_coordinate (n : ℕ) (o x : Site 4 n) (μ : Fin 4)
    (hx : ((x-distantCut n o) μ).val+1=n+3) :
    x μ-o μ=(cutOffset n:ℕ) := by
  have hz : (x μ-distantCut n o μ)+1=0 := by
    calc
      _=(((x μ-distantCut n o μ).val+1:ℕ):ZMod (n+3)):=by simp
      _=((n+3:ℕ):ZMod (n+3)):=by
        exact congrArg (fun k : ℕ=>(k : ZMod (n+3))) hx
      _=0:=ZMod.natCast_self (n+3)
  dsimp only [distantCut] at hz
  push_cast at hz
  linear_combination hz

lemma cutOffset_half (n : ℕ) : 2*cutOffset n≤n+3 := by dsimp [cutOffset];omega

lemma cutOffset_coordinate_dist (n : ℕ) :
    dist (coordinateCircle n 0) (coordinateCircle n (cutOffset n:ℕ))=(cutOffset n:ℝ) := by
  have hnat:=cutOffset_half n
  have hreal : 2*|((cutOffset n:ℕ):ℝ)|≤(n+3:ℝ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hnat
  have h:=CalibrationSeparation.coordinate_dist_eq_abs (n:=n) (j:=(cutOffset n:ℤ))
    (by simpa only [Int.cast_natCast] using hreal)
  have habs : |((cutOffset n:ℕ):ℝ)|=(cutOffset n:ℝ):=abs_of_nonneg (Nat.cast_nonneg _)
  simpa only [Int.cast_natCast,habs] using h

lemma distantCut_distance (n : ℕ) (o x : Site 4 n) (μ : Fin 4)
    (hx : ((x-distantCut n o) μ).val+1=n+3) :
    (cutOffset n:ℝ)≤dist ((o,0):Link 4 n) (x,0) := by
  have he : dist (coordinateCircle n (o μ)) (coordinateCircle n (x μ))=(cutOffset n:ℝ) := by
    calc
      _=‖coordinateCircle n (x μ)-coordinateCircle n (o μ)‖:=by rw [dist_eq_norm,norm_sub_rev]
      _=‖coordinateCircle n (x μ-o μ)‖:=by rw [map_sub]
      _=dist (coordinateCircle n 0) (coordinateCircle n (x μ-o μ)):=by rw [map_zero,dist_zero_left]
      _=_:=by rw [distantCut_coordinate n o x μ hx,cutOffset_coordinate_dist]
  rw [dist_link_eq]
  have h:=dist_le_pi_dist (position ((o,0):Link 4 n)) (position ((x,0):Link 4 n)) μ
  change dist (coordinateCircle n (o μ)) (coordinateCircle n (x μ))≤_ at h
  rw [he] at h
  exact h

lemma distantCut_away (n : ℕ) (o x : Site 4 n) {R : ℝ} (hR : R<(cutOffset n:ℝ))
    (hx : dist ((o,0):Link 4 n) (x,0)≤R) :
    ∀μ : Fin 4,((x-distantCut n o) μ).val+1≠n+3 := by
  intro μ hμ
  exact hR.not_ge ((distantCut_distance n o x μ hμ).trans hx)

lemma lowerSite_sub_double (n : ℕ) (x : Site 4 (doubleIndex n)) (a : Site 4 n) :
    lowerSite (x-doubleSite a)=lowerSite x-a := by
  have hx : MaxwellAveragedBlock.cellPoint (lowerSite x) (parity x)=x := by
    rw [cellPoint_eq_embed,embed_lowerSite_parity]
  calc
    _=lowerSite (MaxwellAveragedBlock.cellPoint (lowerSite x) (parity x)-doubleSite a):=by rw [hx]
    _=lowerSite (MaxwellAveragedBlock.cellPoint (lowerSite x-a) (parity x)):=by rw [cellPoint_sub]
    _=_:=lowerSite_cellPoint _ _

lemma seam_half (n : ℕ) (x : Site 4 (doubleIndex n)) (a : Site 4 n) (μ : Fin 4)
    (hx : ((x-doubleSite a) μ).val+1=doubleIndex n+3) :
    ((lowerSite x-a) μ).val+1=n+3 := by
  rw [←lowerSite_sub_double n x a]
  change (halfCoordinate n ((x-doubleSite a) μ)).val+1=n+3
  rw [val_halfCoordinate]
  dsimp only [doubleIndex] at hx
  omega

lemma seam_project (n : ℕ) (a : Site 4 n) : ∀j (x : Site 4 (scaleIndex n j)) (μ : Fin 4),
    ((x-scaleSite n j a) μ).val+1=scaleIndex n j+3 →
      ((projectSite n j x-a) μ).val+1=n+3 := by
  intro j
  induction j with
  | zero=>intro x μ hx;exact hx
  | succ j ih=>
    intro x μ hx
    exact ih (lowerSite x) μ (seam_half (scaleIndex n j) x (scaleSite n j a) μ hx)

lemma extendFree_mul_site (n : ℕ) (χ : Site 4 (doubleIndex n) → ℂ) (z : RootIndex n → ℂ)
    (e : Link 4 (doubleIndex n)) :
    extendFree n (fun i=>χ (freeEdge n i).1*z i) e=χ e.1*extendFree n z e := by
  by_cases ht : IsTree e
  · rw [extendFree_tree n _ e ht,extendFree_tree n z e ht,mul_zero]
  · obtain ⟨i,rfl⟩:=freeEdge_surjective n e ht
    rw [extendFree_freeEdge,extendFree_freeEdge]

/-- The charged phase at each actual independent free edge, at its own level. -/
def noiseCharge (n : ℕ) (b : ℕ → Fin 4 → Circle) (a : Site 4 n) :
    (j : ℕ) → NoiseIndex n j → ℂ
  | 0,i=>charge (scaleIndex n 1) (b 1) (scaleSite n 1 a) (freeEdge n i).1
  | j+1,.inl i=>noiseCharge n b a j i
  | j+1,.inr i=>charge (scaleIndex n (j+2)) (b (j+2)) (scaleSite n (j+2) a)
      (freeEdge (scaleIndex n (j+1)) i).1

lemma noiseCharge_norm (n : ℕ) (b : ℕ → Fin 4 → Circle) (a : Site 4 n) :
    ∀j (i : NoiseIndex n j),‖noiseCharge n b a j i‖=1 := by
  intro j
  induction j with
  | zero=>intro i;exact charge_norm _ _ _ _
  | succ j ih=>intro i;cases i with
    | inl i=>exact ih i
    | inr i=>exact charge_norm _ _ _ _

lemma finest_twist (n j : ℕ) (b : ℕ → Fin 4 → Circle) (a : Site 4 n)
    (z : NoiseIndex n j → ℂ) (e : Link 4 (scaleIndex n (j+1))) :
    finestAmplitude n j (fun i=>noiseCharge n b a j i*z i) e=
      charge (scaleIndex n (j+1)) (b (j+1)) (scaleSite n (j+1) a) e.1*finestAmplitude n j z e := by
  cases j with
  | zero=>exact extendFree_mul_site n _ z e
  | succ j=>exact extendFree_mul_site (scaleIndex n (j+1)) _ (fun i=>z (.inr i)) e

lemma parent_twist (n j : ℕ) (b : ℕ → Fin 4 → Circle) (a : Site 4 n)
    (z : NoiseIndex n j → ℂ) (e : Link 4 (scaleIndex n j)) :
    parentAmplitude n j (fun i=>noiseCharge n b a j i*z i) e=
      charge (scaleIndex n j) (b j) (scaleSite n j a) e.1*parentAmplitude n j z e := by
  cases j with
  | zero=>change 0=_*0;rw [mul_zero]
  | succ j=>exact finest_twist n j b a (fun i=>z (.inl i)) e

lemma mismatch_twist_away (n j : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (a : Site 4 n) (z : NoiseIndex n j → ℂ)
    (l : Link 4 (scaleIndex n j))
    (hl : ((l.1-scaleSite n j a) l.2).val+1≠scaleIndex n j+3) :
    mismatchL n j (fun k μ=>(b k μ:ℂ)) (fun i=>noiseCharge n b a j i*z i) l=
      charge (scaleIndex n j) (b j) (scaleSite n j a) l.1*mismatchL n j (fun _ _=>1) z l := by
  rw [mismatchL_apply,mismatchL_apply]
  change parentAmplitude n j (fun i=>noiseCharge n b a j i*z i) l-
    MaxwellAveragedBackground.block (fun μ=>(b (j+1) μ:ℂ)^2)
      (finestAmplitude n j (fun i=>noiseCharge n b a j i*z i)) l=_
  have hf : finestAmplitude n j (fun i=>noiseCharge n b a j i*z i)=
      fun e=>charge (scaleIndex n (j+1)) (b (j+1)) (scaleSite n (j+1) a) e.1*finestAmplitude n j z e :=
    funext (finest_twist n j b a z)
  rw [parent_twist,hf]
  erw [block_charge_away (scaleIndex n j) (b j) (b (j+1)) (hb j) (scaleSite n j a) (finestAmplitude n j z) l hl]
  simp only [Pi.sub_apply,one_pow]
  ring

def goodLink (n : ℕ) (a : Site 4 n) (l : Link 4 n) : Prop:=((l.1-a) l.2).val+1≠n+3

def penaltyGood (n : ℕ) (a : Site 4 n) : (j : ℕ) → PenaltyRow n j → Prop
  | 0,l=>goodLink n a l
  | j+1,.inl l=>goodLink (scaleIndex n (j+1)) (scaleSite n (j+1) a) l
  | j+1,.inr r=>penaltyGood n a j r

def rowGood (n j : ℕ) (a : Site 4 n) : RowIndex n j → Prop
  | .inl p=>goodLink (scaleIndex n (j+1)) (scaleSite n (j+1) a) (p.1,p.2.1.1) ∧
      goodLink (scaleIndex n (j+1)) (scaleSite n (j+1) a) (p.1,p.2.1.2)
  | .inr r=>penaltyGood n a j r

def penaltyCharge (n : ℕ) (b : ℕ → Fin 4 → Circle) (a : Site 4 n) :
    (j : ℕ) → PenaltyRow n j → ℂ
  | 0,l=>charge n (b 0) a l.1
  | j+1,.inl l=>charge (scaleIndex n (j+1)) (b (j+1)) (scaleSite n (j+1) a) l.1
  | j+1,.inr r=>penaltyCharge n b a j r

def rowCharge (n j : ℕ) (b : ℕ → Fin 4 → Circle) (a : Site 4 n) : RowIndex n j → ℂ
  | .inl p=>charge (scaleIndex n (j+1)) (b (j+1)) (scaleSite n (j+1) a) p.1
  | .inr r=>penaltyCharge n b a j r

lemma penaltyCharge_norm (n : ℕ) (b : ℕ → Fin 4 → Circle) (a : Site 4 n) :
    ∀j (r : PenaltyRow n j),‖penaltyCharge n b a j r‖=1 := by
  intro j
  induction j with
  | zero=>intro l;exact charge_norm _ _ _ _
  | succ j ih=>intro r;cases r with
    | inl l=>exact charge_norm _ _ _ _
    | inr r=>exact ih r

lemma rowCharge_norm (n j : ℕ) (b : ℕ → Fin 4 → Circle) (a : Site 4 n) (r : RowIndex n j) :
    ‖rowCharge n j b a r‖=1 := by
  cases r with
  | inl p=>exact charge_norm _ _ _ _
  | inr r=>exact penaltyCharge_norm n b a j r

lemma penalty_twist_away (n : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (a : Site 4 n) :
    ∀j (z : NoiseIndex n j → ℂ) (r : PenaltyRow n j),penaltyGood n a j r →
      penaltyL n (fun k μ=>(b k μ:ℂ)) j (fun i=>noiseCharge n b a j i*z i) r=
        penaltyCharge n b a j r*penaltyL n (fun _ _=>1) j z r := by
  intro j
  induction j with
  | zero=>intro z l hl;exact mismatch_twist_away n 0 b hb a z l hl
  | succ j ih=>
    intro z r hr
    cases r with
    | inl l=>exact mismatch_twist_away n (j+1) b hb a z l hr
    | inr r=>exact ih (fun i=>z (.inl i)) r hr

lemma row_twist_away (n j : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (a : Site 4 n) (α : ℝ)
    (z : NoiseIndex n j → ℂ) (r : RowIndex n j) (hr : rowGood n j a r) :
    rowL n j α (fun k μ=>(b k μ:ℂ)) (fun i=>noiseCharge n b a j i*z i) r=
      rowCharge n j b a r*rowL n j α (fun _ _=>1) z r := by
  cases r with
  | inl p=>
    change curlL (fun μ=>(b (j+1) μ:ℂ)^2) (finestL n j (fun i=>noiseCharge n b a j i*z i)) p=
      charge (scaleIndex n (j+1)) (b (j+1)) (scaleSite n (j+1) a) p.1*
        curlL (fun μ=>(1:ℂ)^2) (finestL n j z) p
    rw [curlL_apply,curlL_apply,finestL_apply,finestL_apply]
    have hf : finestAmplitude n j (fun i=>noiseCharge n b a j i*z i)=
        fun e=>charge (scaleIndex n (j+1)) (b (j+1)) (scaleSite n (j+1) a) e.1*finestAmplitude n j z e :=
      funext (finest_twist n j b a z)
    rw [hf]
    simp only [one_pow]
    exact curl_charge_away (scaleIndex n (j+1)) (b (j+1)) (scaleSite n (j+1) a) p.1
      (finestAmplitude n j z) p.2.1.1 p.2.1.2 hr.1 hr.2
  | inr r=>
    change (Real.sqrt α:ℂ)*penaltyL n (fun k μ=>(b k μ:ℂ)) j (fun i=>noiseCharge n b a j i*z i) r=
      penaltyCharge n b a j r*((Real.sqrt α:ℂ)*penaltyL n (fun _ _=>1) j z r)
    rw [penalty_twist_away n b hb a j z r hr]
    ring

lemma rowMatrix_twist_away (n j : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (a : Site 4 n) (α : ℝ)
    (r : RowIndex n j) (hr : rowGood n j a r) (i : NoiseIndex n j) :
    rowMatrix n j α (fun k μ=>(b k μ:ℂ)) r i*noiseCharge n b a j i=
      rowCharge n j b a r*rowMatrix n j α (fun _ _=>1) r i := by
  have h:=row_twist_away n j b hb a α (Pi.single i (1:ℂ)) r hr
  have hz : (fun k : NoiseIndex n j=>noiseCharge n b a j k*(Pi.single i (1:ℂ) : NoiseIndex n j → ℂ) k)=
      noiseCharge n b a j i • (Pi.single i (1:ℂ) : NoiseIndex n j → ℂ) := by
    funext k
    by_cases hk : k=i
    · subst k;simp only [Pi.single_eq_same,Pi.smul_apply,smul_eq_mul,mul_one]
    · simp [hk,smul_eq_mul]
  rw [hz] at h
  simpa only [rowMatrix,LinearMap.toMatrix'_apply,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm] using h

lemma rowMatrix_phase (n j : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (a : Site 4 n) (α : ℝ)
    (r : RowIndex n j) (hr : rowGood n j a r) (i : NoiseIndex n j) :
    rowMatrix n j α (fun k μ=>(b k μ:ℂ)) r i=
      rowCharge n j b a r*rowMatrix n j α (fun _ _=>1) r i*star (noiseCharge n b a j i) := by
  have h:=congrArg (fun z : ℂ=>z*star (noiseCharge n b a j i))
    (rowMatrix_twist_away n j b hb a α r hr i)
  have hu : noiseCharge n b a j i*star (noiseCharge n b a j i)=1 := by
    rw [Complex.star_def,mul_comm,Complex.conj_mul',noiseCharge_norm];norm_num
  rw [mul_assoc,hu,mul_one] at h
  exact h

lemma penaltyGood_of_projectGood (n : ℕ) (a : Site 4 n) :
    ∀j (r : PenaltyRow n j),
      (∀μ : Fin 4,(( (penaltyOrigin n j r).1-a) μ).val+1≠n+3) → penaltyGood n a j r := by
  intro j
  induction j with
  | zero=>intro l hl;exact hl l.2
  | succ j ih=>
    intro r hr
    cases r with
    | inl l=>
      intro hl
      apply hr l.2
      have h:=seam_project n a (j+1) l.1 l.2 hl
      simpa only [penaltyOrigin,projectLink_fst] using h
    | inr r=>exact ih r hr

lemma rowGood_of_projectGood (n j : ℕ) (a : Site 4 n) (r : RowIndex n j)
    (hr : ∀μ : Fin 4,(((rowOrigin n j r).1-a) μ).val+1≠n+3) :rowGood n j a r := by
  cases r with
  | inl p=>
    constructor
    · intro hp
      apply hr p.2.1.1
      have h:=seam_project n a (j+1) p.1 p.2.1.1 hp
      simpa only [rowOrigin,projectLink_fst] using h
    · intro hp
      apply hr p.2.1.2
      have h:=seam_project n a (j+1) p.1 p.2.1.2 hp
      simpa only [rowOrigin,projectLink_fst] using h
  | inr r=>exact penaltyGood_of_projectGood n a j r hr

/-- Exact local diagonal-unitary conjugacy; distant rows vanish for both backgrounds. -/
lemma gramMatrix_local_phase (n j : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (a : Site 4 n) (α : ℝ)
    (i k : NoiseIndex n j)
    (hgood : ∀r : RowIndex n j,dist (origin n j i) (rowOrigin n j r)≤2 → rowGood n j a r) :
    gramMatrix n j α (fun k μ=>(b k μ:ℂ)) i k=
      noiseCharge n b a j i*gramMatrix n j α (fun _ _=>1) i k*star (noiseCharge n b a j k) := by
  simp only [gramMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro r _
  by_cases hr : dist (origin n j i) (rowOrigin n j r)≤2
  · have hg:=hgood r hr
    rw [rowMatrix_phase n j b hb a α r hg i,rowMatrix_phase n j b hb a α r hg k]
    simp only [star_mul,star_star]
    have hu : star (rowCharge n j b a r)*rowCharge n j b a r=1 := by
      rw [Complex.star_def,Complex.conj_mul',rowCharge_norm];norm_num
    calc
      _=(noiseCharge n b a j i*(star (rowMatrix n j α (fun _ _=>1) r i)*
        rowMatrix n j α (fun _ _=>1) r k)*star (noiseCharge n b a j k))*
          (star (rowCharge n j b a r)*rowCharge n j b a r):=by ring
      _=_:=by rw [hu,mul_one]
  · have hfar : 2<dist (origin n j i) (rowOrigin n j r):=lt_of_not_ge hr
    simp only [rowMatrix_zero n j α (fun k μ=>(b k μ:ℂ)) r i hfar,
      rowMatrix_zero n j α (fun _ _=>1) r i hfar,star_zero,zero_mul,mul_zero]

lemma step_local_phase (n j : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (a : Site 4 n) (α M : ℝ)
    (i k : NoiseIndex n j)
    (hgood : ∀r : RowIndex n j,dist (origin n j i) (rowOrigin n j r)≤2 → rowGood n j a r) :
    Mettapedia.ProbabilityTheory.FiniteRangeLogDet.step (gramMatrix n j α (fun k μ=>(b k μ:ℂ))) M i k=
      noiseCharge n b a j i*Mettapedia.ProbabilityTheory.FiniteRangeLogDet.step
        (gramMatrix n j α (fun _ _=>1)) M i k*star (noiseCharge n b a j k) := by
  have he : (1 : Matrix (NoiseIndex n j) (NoiseIndex n j) ℂ) i k=
      noiseCharge n b a j i*(1 : Matrix (NoiseIndex n j) (NoiseIndex n j) ℂ) i k*star (noiseCharge n b a j k) := by
    by_cases hik : i=k
    · subst k
      simp only [Matrix.one_apply_eq,mul_one]
      rw [Complex.star_def,mul_comm,Complex.conj_mul',noiseCharge_norm];norm_num
    · simp only [Matrix.one_apply_ne hik,mul_zero,zero_mul]
  simp only [Mettapedia.ProbabilityTheory.FiniteRangeLogDet.step,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  rw [gramMatrix_local_phase n j b hb a α i k hgood]
  conv_lhs=>rw [he]
  ring

lemma rowGood_near_distant (n j : ℕ) (o : Site 4 n) {R : ℝ}
    (hR : R+2<(cutOffset n:ℝ)) (i : NoiseIndex n j)
    (hi : dist ((o,0):Link 4 n) (origin n j i)≤R)
    (r : RowIndex n j) (hr : dist (origin n j i) (rowOrigin n j r)≤2) :
    rowGood n j (distantCut n o) r := by
  apply rowGood_of_projectGood
  apply distantCut_away n o (rowOrigin n j r).1 hR
  have he : dist ((o,0):Link 4 n) ((rowOrigin n j r).1,0)=dist ((o,0):Link 4 n) (rowOrigin n j r) := by
    rw [dist_link_eq,dist_link_eq]
    rfl
  rw [he]
  exact (dist_triangle ((o,0):Link 4 n) (origin n j i) (rowOrigin n j r)).trans (add_le_add hi hr)

open Mettapedia.ProbabilityTheory

/-- All short closed-path traces agree for the actual full history matrices. -/
lemma trace_step_pow_flat_eq (n j : ℕ) (α M : ℝ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (N : ℕ) (hL : 8*N+8≤n+3) (k : ℕ) (hk : k≤N) :
    ((FiniteRangeLogDet.step (gramMatrix n j α (fun k μ=>(b k μ:ℂ))) M)^k).trace=
      ((FiniteRangeLogDet.step (gramMatrix n j α (fun _ _=>1)) M)^k).trace := by
  let : PseudoMetricSpace (NoiseIndex n j):=PseudoMetricSpace.induced (origin n j) inferInstance
  have hn : 4*N+3≤cutOffset n:=by dsimp only [cutOffset];omega
  have hR : (N:ℝ)*4+2<(cutOffset n:ℝ) := by
    have hc : (4:ℝ)*N+3≤(cutOffset n:ℝ):=by exact_mod_cast hn
    linarith only [hc]
  let d : NoiseIndex n j → NoiseIndex n j → ℂ:=
    fun i x=>noiseCharge n b (distantCut n (origin n j i).1) j x
  have hd (i x : NoiseIndex n j) : ‖d i x‖=1:=noiseCharge_norm n b _ j x
  have hrange : FiniteRangeResolvent.FiniteRange
      (FiniteRangeLogDet.step (gramMatrix n j α (fun k μ=>(b k μ:ℂ))) M) 4 :=
    FiniteRangeLogDet.step_range _ M (by norm_num) (gramMatrix_range n j α _)
  have he : ∀i x : NoiseIndex n j,dist i x≤(N:ℝ)*4 → ∀y : NoiseIndex n j,
      FiniteRangeLogDet.step (gramMatrix n j α (fun k μ=>(b k μ:ℂ))) M x y=
        d i x*FiniteRangeLogDet.step (gramMatrix n j α (fun _ _=>1)) M x y*star (d i y) := by
    intro i x hx y
    apply step_local_phase n j b hb (distantCut n (origin n j i).1) α M x y
    intro r hr
    apply rowGood_near_distant n j (origin n j i).1 hR x ?_ r hr
    have hh : dist (((origin n j i).1,0):Link 4 n) (origin n j x)=
        dist (origin n j i) (origin n j x) := by
      rw [dist_link_eq,dist_link_eq]
      rfl
    rw [hh]
    exact hx
  exact FiniteRangeLogDet.local_diagonal_conj_trace_pow _ _ (by norm_num : (0:ℝ)≤4) hrange N d hd he k hk

/-- The complete finite logarithm-polynomial entropy vanishes before winding. -/
lemma entropyTruncation_eq_zero (n j : ℕ) (α : ℝ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (N : ℕ) (hL : 8*N+8≤n+3) :
    entropyTruncation n j α b N=0 := by
  unfold entropyTruncation FiniteRangeLogDet.truncation
  have hs : (∑k∈range N,((FiniteRangeLogDet.step (gramMatrix n j α (fun k μ=>(b k μ:ℂ)))
      (jointUpper α+jointRate α j))^(k+1)).trace.re/(k+1))=
      ∑k∈range N,((FiniteRangeLogDet.step (gramMatrix n j α (fun _ _=>1))
        (jointUpper α+jointRate α j))^(k+1)).trace.re/(k+1) := by
    apply sum_congr rfl
    intro k hk
    rw [trace_step_pow_flat_eq n j α _ b hb N hL (k+1) (Nat.succ_le_of_lt (mem_range.mp hk))]
  rw [hs,sub_self]

/-- The actual fixed-volume Haar-limit coefficient, with every determinant retained. -/
def flatEntropy (n j : ℕ) (α : ℝ) (b : ℕ → Fin 4 → Circle) : ℝ:=
  Real.log (gramMatrix n j α (fun k μ=>(b k μ:ℂ))).det.re-
    Real.log (gramMatrix n j α (fun _ _=>1)).det.re

/-- Only the rigorously bounded logarithm-series tail can depend on flat holonomy. -/
theorem flat_entropy_winding_tail {α : ℝ} (hα : 0<α) (j N n : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (hL : 8*N+8≤n+3) :
    |flatEntropy n j α b|≤
        entropyTail α j N*(Fintype.card (Site 4 n):ℝ) := by
  have h:=entropy_truncation_error hα j N n b hb
  rw [entropyTruncation_eq_zero n j α b hb N hL,sub_zero] at h
  exact h

lemma geometric_div_eight {q : ℝ} (hq : 0<q) (hq1 : q<1) (L : ℕ) :
    q^(L/8)≤q⁻¹*Real.exp ((Real.log q/8)*(L:ℝ)) := by
  have hn : L<8*(L/8+1):=by omega
  have hc : (L:ℝ)<8*((L/8:ℕ)+1):=by exact_mod_cast hn
  have hf : (L:ℝ)/8-1≤(L/8:ℕ):=by linarith only [hc]
  have hl : Real.log q<0:=Real.log_neg hq hq1
  calc
    _=Real.exp (((L/8:ℕ):ℝ)*Real.log q):=by rw [Real.exp_nat_mul,Real.exp_log hq]
    _≤Real.exp (((L:ℝ)/8-1)*Real.log q):=Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hf hl.le)
    _=q⁻¹*Real.exp ((Real.log q/8)*(L:ℝ)):=by
      rw [show ((L:ℝ)/8-1)*Real.log q=-Real.log q+(Real.log q/8)*(L:ℝ) by ring,
        Real.exp_add,Real.exp_neg,Real.exp_log hq]

/-- A positive volume-independent rate at each fixed depth. -/
def windingRate (α : ℝ) (j : ℕ) : ℝ:=jointDecayRate α j/2

/-- The full independent-coordinate multiplicity is retained. -/
def windingConstant (α : ℝ) (j : ℕ) : ℝ:=
  2*(SU2WilsonAveragedPressure.noiseMultiplicity j:ℝ)/(jointDecayFactor α j*(1-jointDecayFactor α j))

lemma windingRate_pos {α : ℝ} (hα : 0<α) (j : ℕ) : 0<windingRate α j:=
  div_pos (jointDecayRate_pos hα j) (by norm_num)

lemma windingConstant_pos {α : ℝ} (hα : 0<α) (j : ℕ) : 0<windingConstant α j := by
  have hm : (0:ℝ)<SU2WilsonAveragedPressure.noiseMultiplicity j:=by exact_mod_cast SU2WilsonAveragedPressure.noiseMultiplicity_pos j
  have hq:=jointDecayFactor_bounds hα j
  exact div_pos (mul_pos (by norm_num) hm) (mul_pos hq.1 (sub_pos.mpr hq.2))

/-- Explicit constants precede volume and compatible constant Cartan roots. -/
theorem flat_entropy_exponential {α : ℝ} (hα : 0<α) (j n : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (hL : 8≤n+3) :
    |flatEntropy n j α b|≤windingConstant α j*(n+3:ℝ)^4*
      Real.exp (-windingRate α j*(n+3:ℝ)) := by
  let K:=(n+3)/8
  have hK : 1≤K:=by dsimp only [K];omega
  have hfit : 8*(K-1)+8≤n+3:=by dsimp only [K];omega
  have h:=flat_entropy_winding_tail hα j (K-1) n b hb hfit
  have hcard : (Fintype.card (Site 4 n):ℝ)=(n+3:ℝ)^4 := by
    simp only [Site,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat]
  rw [hcard] at h
  simp only [entropyTail,Nat.sub_add_cancel hK] at h
  have hq:=jointDecayFactor_bounds hα j
  have hg:=geometric_div_eight hq.1 hq.2 (n+3)
  have hc:=mul_le_mul_of_nonneg_left hg (show 0≤2*(SU2WilsonAveragedPressure.noiseMultiplicity j:ℝ) by positivity)
  have hd:=div_le_div_of_nonneg_right hc (sub_pos.mpr hq.2).le
  have hp:=mul_le_mul_of_nonneg_right hd (pow_nonneg (show (0:ℝ)≤n+3 by positivity) 4)
  apply h.trans (hp.trans_eq ?_)
  dsimp only [K,windingConstant,windingRate,jointDecayRate]
  rw [show -(-Real.log (jointDecayFactor α j)/4/2)*(n+3:ℝ)=
      (Real.log (jointDecayFactor α j)/8)*(n+3:ℝ) by ring]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  push_cast
  ring

open Filter
open scoped Topology

/-- The actual normalized Haar free energy has this limit at fixed volume and depth. -/
theorem tendsto_haar_flatEntropy {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    Tendsto (fun t : ℝ=>SU2WilsonAveragedLaplace.generatedFreeEnergy n j ((t^2)⁻¹) α
      (circleFamily n b 0)) (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 (flatEntropy n j α b)) :=
  tendsto_generatedFreeEnergy_det hα n j b hb

lemma windingEnvelope_tendsto {α : ℝ} (hα : 0<α) (j : ℕ) :
    Tendsto (fun n : ℕ=>windingConstant α j*(n+3:ℝ)^4*
      Real.exp (-windingRate α j*(n+3:ℝ))) atTop (𝓝 (0:ℝ)) := by
  have hm:=windingRate_pos hα j
  have hx : Tendsto (fun n : ℕ=>windingRate α j*(n+3:ℝ)) atTop atTop := by
    have hs : Tendsto (fun n : ℕ => ((n+3 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
    have h:=Tendsto.const_mul_atTop hm hs
    simpa only [Nat.cast_add,Nat.cast_ofNat] using h
  have ht:=(Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp hx
  have h:=ht.const_mul (windingConstant α j/(windingRate α j)^4)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [] with n
  change (windingConstant α j/(windingRate α j)^4)*
      ((windingRate α j*(n+3:ℝ))^4*Real.exp (-(windingRate α j*(n+3:ℝ))))=_
  rw [mul_pow]
  field_simp [hm.ne']

/-- Arbitrary volume-dependent compatible roots are covered at fixed depth. -/
theorem tendsto_flatEntropy_volume {α : ℝ} (hα : 0<α) (j : ℕ)
    (b : ℕ → ℕ → Fin 4 → Circle) (hb : ∀n k μ,(b n (k+1) μ)^2=b n k μ) :
    Tendsto (fun n=>flatEntropy n j α (b n)) atTop (𝓝 (0:ℝ)) := by
  have he : ∀ᶠn : ℕ in atTop,‖flatEntropy n j α (b n)‖≤
      windingConstant α j*(n+3:ℝ)^4*Real.exp (-windingRate α j*(n+3:ℝ)) := by
    filter_upwards [eventually_ge_atTop 5] with n hn
    simpa only [Real.norm_eq_abs] using flat_entropy_exponential hα j n (b n) (hb n) (by omega)
  exact squeeze_zero_norm' he (windingEnvelope_tendsto hα j)

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSeamLocality
