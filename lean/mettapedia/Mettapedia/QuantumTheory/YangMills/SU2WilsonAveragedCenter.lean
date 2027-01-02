import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCartanJets
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLimit
import Mathlib.GroupTheory.Subgroup.Center
/-!
# Exact center symmetry of the actual averaged Wilson law

A flat center-valued field multiplies every common-endpoint path by its
coarse center factor. The complete normalized quaternion kernel is
covariant, including its field-dependent Haar normalizer and zero centers.
Pointwise Haar translations preserve every actual history measure.

Compatible center backgrounds exist at all finite depths by the existing
reference lift. This constructs a background symmetry, not a replacement
block or integration chart. The actual generated density, normalized
probability law and identity-normalized free energy retain the symmetry
for all real beta and alpha. In particular, every flat center-valued
coarse field, and every gauge transform of it, has generated free energy
exactly zero at every volume and finite depth.

A concrete minus-identity field is nontrivial and flat on every torus.
On the side-three torus it has a closed winding Wilson path with nonidentity
holonomy, while its generated free energy is exactly zero.

This finite-volume symmetry does not prove a phase statement, control
noncentral flat holonomies, or establish curvature-relative entropy and
nonlinear spatial covariance decay.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
noncomputable section
open Finset MeasureTheory
open scoped Classical Quaternion
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCenter
open Mettapedia.QuantumTheory.YangMills
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedPaths
variable {E F : Type*} [Group E] [Group F]

def centralMul (E : Type*) [Group E] : E × Subgroup.center E →* E where
  toFun p:=p.1*p.2
  map_one':=by simp
  map_mul' p q:=by
    have hc : Commute (p.2:E) q.1:=(Subgroup.mem_center_iff.mp p.2.property q.1).symm
    exact (hc.mul_mul_mul_comm p.1 (q.2:E)).symm

lemma walk_map {n : ℕ} (f : E →* F) (U : Link 4 n → E) (x : Site 4 n) (ds : List (Fin 4)) :
    walk (fun e=>f (U e)) x ds=f (walk U x ds) := by
  induction ds generalizing x with
  | nil=>simp only [walk,map_one]
  | cons μ ds ih=>simp only [walk,ih,map_mul]

lemma path_map {n : ℕ} (f : E →* F) (U : Link 4 (doubleIndex n) → E)
    (l : Link 4 n) (ε : MaxwellAveragedBlock.Cell 4) :
    path (fun e=>f (U e)) l ε=f (path U l ε) := by
  simp only [path,connector,walk_map,map_mul,map_inv]

lemma walk_prod {n : ℕ} (U : Link 4 n → E) (B : Link 4 n → F) (x : Site 4 n) (ds : List (Fin 4)) :
    walk (fun e=>(U e,B e)) x ds=(walk U x ds,walk B x ds) := by
  induction ds generalizing x with
  | nil=>rfl
  | cons μ ds ih=>rw [walk,ih,walk,walk];rfl

lemma path_prod {n : ℕ} (U : Link 4 (doubleIndex n) → E) (B : Link 4 (doubleIndex n) → F)
    (l : Link 4 n) (ε : MaxwellAveragedBlock.Cell 4) :
    path (fun e=>(U e,B e)) l ε=(path U l ε,path B l ε) := by
  simp only [path,connector,walk_prod]
  rfl

lemma path_central {n : ℕ} (U : Link 4 (doubleIndex n) → E)
    (B : Link 4 (doubleIndex n) → Subgroup.center E) (l : Link 4 n) (ε : MaxwellAveragedBlock.Cell 4) :
    path (fun e=>U e*(B e:E)) l ε=path U l ε*path (fun e=>(B e:E)) l ε := by
  have h:=path_map (centralMul E) (fun e=>(U e,B e)) l ε
  rw [path_prod] at h
  change path (fun e=>U e*(B e:E)) l ε=path U l ε*((path B l ε : Subgroup.center E):E) at h
  have hb:=path_map (Subgroup.subtype (Subgroup.center E)) B l ε
  change path (fun e=>(B e:E)) l ε=((path B l ε : Subgroup.center E):E) at hb
  rw [←hb] at h
  exact h

lemma holonomy_map (f : E →* F) (v : Fin 4 → E) :
    holonomy (fun i=>f (v i))=f (holonomy v) := by
  simp only [holonomy,map_mul,map_inv]

lemma holonomy_central (v : Fin 4 → E) (b : Fin 4 → Subgroup.center E) :
    holonomy (fun i=>v i*(b i:E))=holonomy v*holonomy (fun i=>(b i:E)) := by
  have h:=holonomy_map (centralMul E) (fun i=>(v i,b i))
  have hp : holonomy (fun i=>(v i,b i))=(holonomy v,holonomy b):=by rfl
  rw [hp] at h
  change holonomy (fun i=>v i*(b i:E))=holonomy v*((holonomy b : Subgroup.center E):E) at h
  have hb:=holonomy_map (Subgroup.subtype (Subgroup.center E)) b
  change holonomy (fun i=>(b i:E))=((holonomy b : Subgroup.center E):E) at hb
  rw [←hb] at h
  exact h

open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonBlockIntegration
open SU2WilsonAveragedKernel SU2WilsonAveragedBlock SU2WilsonAveragedCartanJets
open SU2WilsonAveragedEntropy SU2WilsonAveragedLaplace WilsonBlockGauge

def centerField {n : ℕ} (B : Link 4 n → Subgroup.center SU2) : Field n:=fun e=>B e

lemma holonomy_eq_one {n : ℕ} (B : Field n)
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction n B=0) (p : Plaquette 4 n) :
    holonomy (fun i=>B (linkAt p i))=1 := by
  apply (potential_zero_iff _).mp
  exact le_antisymm ((SU2WilsonAssembly.ScaleTwo.plaquette_potential_le_totalAction n B p).trans hB.le)
    (potential_bounds _).1

lemma action_central {n : ℕ} (U : Field n) (B : Link 4 n → Subgroup.center SU2)
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction n (centerField B)=0) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (U*centerField B)=SU2WilsonAssembly.ScaleTwo.totalAction n U := by
  simp only [SU2WilsonAssembly.ScaleTwo.totalAction_apply,Pi.mul_apply,centerField]
  apply sum_congr rfl
  intro p _
  have hp:=holonomy_eq_one (centerField B) hB p
  change holonomy (fun i=>(B (linkAt p i):SU2))=1 at hp
  rw [holonomy_central,hp,mul_one]

lemma mean_central {n : ℕ} (U : Field (doubleIndex n))
    (B : Link 4 (doubleIndex n) → Subgroup.center SU2)
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (centerField B)=0) (l : Link 4 n) :
    mean (U*centerField B) l=mean U l*quaternion (blockField (centerField B) l) := by
  have hp (ε : MaxwellAveragedBlock.Cell 4) : path (centerField B) l ε=blockField (centerField B) l :=
    path_flat_eq_block (centerField B) hB l ε
  have hpath (ε : MaxwellAveragedBlock.Cell 4) :
      path (U*centerField B) l ε=path U l ε*blockField (centerField B) l := by
    change path (fun e=>U e*(B e:SU2)) l ε=_
    rw [path_central]
    change path U l ε*path (centerField B) l ε=_
    rw [hp]
  simp only [mean,hpath,quaternion_mul,←sum_mul,smul_mul_assoc]

lemma rho_right (s : ℝ) (b v : SU2) (q : ℍ) :
    rho s (q*quaternion b) (v*b)=rho s q v := by
  have h:=rho_frame s 1 b⁻¹ v q
  simpa only [frame_apply,quaternion_one,one_mul,inv_inv] using h

lemma density_central {n : ℕ} (s : ℝ) (V : Field n) (U : Field (doubleIndex n))
    (B : Link 4 (doubleIndex n) → Subgroup.center SU2)
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (centerField B)=0) :
    density n s (V*blockField (centerField B),U*centerField B)=density n s (V,U) := by
  apply prod_congr rfl
  intro l _
  change rho s (mean (U*centerField B) l) (V l*blockField (centerField B) l)=_
  rw [mean_central U B hB l]
  exact rho_right s _ _ _


def initialCenterField (n : ℕ) (B : ∀k,Link 4 (scaleIndex n k) → Subgroup.center SU2) : Field n :=
  fun e=>(B 0 e:SU2)

def historyMul (n : ℕ) (B : ∀k,Link 4 (scaleIndex n k) → Subgroup.center SU2) :
    (j : ℕ) → History n j → History n j
  | 0,h=>fun e=>h e*(B 1 e:SU2)
  | j+1,h=>(h.1*centerField (B (j+2)),historyMul n B j h.2)

lemma finest_historyMul (n : ℕ) (B : ∀k,Link 4 (scaleIndex n k) → Subgroup.center SU2)
    (j : ℕ) (h : History n j) :
    finestField n j (historyMul n B j h)=finestField n j h*centerField (B (j+1)) := by
  cases j <;> rfl

@[fun_prop] lemma continuous_historyMul (n : ℕ) (B : ∀k,Link 4 (scaleIndex n k) → Subgroup.center SU2) :
    ∀j,Continuous (historyMul n B j) := by
  intro j
  induction j with
  | zero =>
    change Continuous (fun h : Field (scaleIndex n 1) => h * centerField (B 1))
    exact continuous_id.mul continuous_const
  | succ j ih=>
    change Continuous (fun h : Field (scaleIndex n (j+2)) × History n j=>
      (h.1*centerField (B (j+2)),historyMul n B j h.2))
    exact (continuous_fst.mul continuous_const).prodMk (ih.comp continuous_snd)

lemma field_mul_preserving {n : ℕ} (B : Field n) :
    MeasurePreserving (fun U : Field n=>U*B) (volume : Measure (Field n)) volume := by
  exact measurePreserving_pi (fun _=>(volume : Measure SU2)) (fun _=>volume)
    (fun l=>measurePreserving_mul_right volume (B l))

lemma historyMul_preserving (n : ℕ) (B : ∀k,Link 4 (scaleIndex n k) → Subgroup.center SU2) :
    ∀j,MeasurePreserving (historyMul n B j) (historyMeasure n j) (historyMeasure n j) := by
  intro j
  induction j with
  | zero=>
    convert! field_mul_preserving (centerField (B 1)) using 1
  | succ j ih=>exact (field_mul_preserving (centerField (B (j+2)))).prod ih

lemma historyKernel_central (n : ℕ) (B : ∀k,Link 4 (scaleIndex n k) → Subgroup.center SU2)
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (centerField (B k))=0)
    (hblock : ∀k,blockField (centerField (B (k+1)))=centerField (B k)) (s : ℝ) :
    ∀j (V : Field n) (h : History n j),
      historyKernel n s j (V*initialCenterField n B,historyMul n B j h)=historyKernel n s j (V,h) := by
  intro j
  induction j with
  | zero=>
    intro V h
    have hd:=density_central s V h (B 1) (hflat 1)
    have hb : blockField (centerField (B 1))=initialCenterField n B:=hblock 0
    rw [hb] at hd
    exact hd
  | succ j ih=>
    intro V h
    have hd:=density_central s (finestField n j h.2) h.1 (B (j+2)) (hflat (j+2))
    rw [hblock (j+1)] at hd
    change density (scaleIndex n (j+1)) s
      (finestField n j (historyMul n B j h.2),h.1*centerField (B (j+2)))*
        historyKernel n s j (V*initialCenterField n B,historyMul n B j h.2)=_
    rw [finest_historyMul,hd,ih]
    rfl

lemma historyCost_central (n : ℕ) (B : ∀k,Link 4 (scaleIndex n k) → Subgroup.center SU2)
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (centerField (B k))=0)
    (hblock : ∀k,blockField (centerField (B (k+1)))=centerField (B k)) (j : ℕ) (β α : ℝ)
    (V : Field n) (h : History n j) :
    historyCost n j β α (V*initialCenterField n B,historyMul n B j h)=historyCost n j β α (V,h) := by
  simp only [historyCost,ContinuousMap.coe_mk,finest_historyMul,
    action_central _ _ (hflat (j+1)),historyKernel_central n B hflat hblock]

lemma relativeDensity_central (n : ℕ) (B : ∀k,Link 4 (scaleIndex n k) → Subgroup.center SU2)
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (centerField (B k))=0)
    (hblock : ∀k,blockField (centerField (B (k+1)))=centerField (B k)) (j : ℕ) (β α : ℝ) (V : Field n) :
    relativeDensity n j β α (V*initialCenterField n B)=relativeDensity n j β α V := by
  rw [←integral_exp_neg_historyCost,←integral_exp_neg_historyCost]
  let F : C(History n j,ℝ):=⟨fun h=>Real.exp (-historyCost n j β α (V*initialCenterField n B,h)),by fun_prop⟩
  have hm:=historyMul_preserving n B j
  have hi:=integral_map_of_stronglyMeasurable (μ:=historyMeasure n j) hm.measurable F.continuous.stronglyMeasurable
  rw [hm.map_eq] at hi
  change (∫h : History n j,F h ∂historyMeasure n j)=_
  rw [hi]
  apply integral_congr_ae
  filter_upwards [] with h
  exact congrArg (fun r : ℝ=>Real.exp (-r)) (historyCost_central n B hflat hblock j β α V h)

lemma generatedFreeEnergy_central (n : ℕ) (B : ∀k,Link 4 (scaleIndex n k) → Subgroup.center SU2)
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (centerField (B k))=0)
    (hblock : ∀k,blockField (centerField (B (k+1)))=centerField (B k)) (j : ℕ) (β α : ℝ) (V : Field n) :
    generatedFreeEnergy n j β α (V*initialCenterField n B)=generatedFreeEnergy n j β α V := by
  rw [generatedFreeEnergy,generatedFreeEnergy,relativeDensity_central n B hflat hblock]


lemma centerField_referenceLift {n : ℕ} (B : Link 4 n → Subgroup.center SU2) :
    centerField (referenceLift B)=referenceLift (centerField B) := by
  funext e
  simp only [centerField,referenceLift]
  split_ifs <;> rfl

def centerFamily (n : ℕ) (B : Link 4 n → Subgroup.center SU2) :
    (k : ℕ) → Link 4 (scaleIndex n k) → Subgroup.center SU2
  | 0=>B
  | k+1=>referenceLift (centerFamily n B k)

lemma centerFamily_block (n : ℕ) (B : Link 4 n → Subgroup.center SU2) (k : ℕ) :
    blockField (centerField (centerFamily n B (k+1)))=centerField (centerFamily n B k) := by
  rw [centerFamily,centerField_referenceLift,blockField_referenceLift]

lemma centerFamily_flat (n : ℕ) (B : Link 4 n → Subgroup.center SU2)
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction n (centerField B)=0) :
    ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (centerField (centerFamily n B k))=0 := by
  intro k
  induction k with
  | zero=>exact hB
  | succ k ih=>
    change SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex (scaleIndex n k))
      (centerField (referenceLift (centerFamily n B k)))=0
    rw [centerField_referenceLift,SU2WilsonAssembly.ScaleTwo.totalAction_referenceLift,ih,mul_zero]

lemma relativeDensity_flatCenter (n : ℕ) (B : Link 4 n → Subgroup.center SU2)
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction n (centerField B)=0) (j : ℕ) (β α : ℝ) (V : Field n) :
    relativeDensity n j β α (V*centerField B)=relativeDensity n j β α V :=
  relativeDensity_central n (centerFamily n B) (centerFamily_flat n B hB) (centerFamily_block n B) j β α V

lemma generatedFreeEnergy_flatCenter (n : ℕ) (B : Link 4 n → Subgroup.center SU2)
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction n (centerField B)=0) (j : ℕ) (β α : ℝ) (V : Field n) :
    generatedFreeEnergy n j β α (V*centerField B)=generatedFreeEnergy n j β α V := by
  rw [generatedFreeEnergy,generatedFreeEnergy,relativeDensity_flatCenter n B hB]

lemma generatedFreeEnergy_flatCenter_zero (n : ℕ) (B : Link 4 n → Subgroup.center SU2)
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction n (centerField B)=0) (j : ℕ) (β α : ℝ) :
    generatedFreeEnergy n j β α (centerField B)=0 := by
  have h:=generatedFreeEnergy_flatCenter n B hB j β α 1
  rw [one_mul] at h
  rw [h,generatedFreeEnergy,div_self (relativeDensity_pos n j β α 1).ne',Real.log_one,neg_zero]


def minusOne : SU2:=SU2WilsonAveragedFlat.cartan (-1) (by simp)

lemma quaternion_minusOne : quaternion minusOne=-(1:ℍ) := by
  rw [minusOne,SU2WilsonAveragedFlat.quaternion_cartan]
  ext <;> norm_num

lemma minusOne_ne_one : minusOne≠1 := by
  intro h
  have hh:=congrArg (fun g : SU2=>(quaternion g).re) h
  rw [quaternion_minusOne,quaternion_one] at hh
  norm_num at hh

lemma minusOne_mem_center : minusOne∈Subgroup.center SU2 := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply quaternion_injective
  simp only [quaternion_mul,quaternion_minusOne,mul_neg,neg_mul,mul_one,one_mul]

lemma minusOne_mul_self : minusOne*minusOne=1 := by
  apply quaternion_injective
  simp only [quaternion_mul,quaternion_minusOne,quaternion_one,neg_mul_neg,mul_one]

def minusField (n : ℕ) : Link 4 n → Subgroup.center SU2:=fun _=>⟨minusOne,minusOne_mem_center⟩

lemma minusField_flat (n : ℕ) : SU2WilsonAssembly.ScaleTwo.totalAction n (centerField (minusField n))=0 := by
  rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
  apply sum_eq_zero
  intro p _
  have hp : holonomy (fun i=>centerField (minusField n) (linkAt p i))=1 := by
    change minusOne*minusOne*minusOne⁻¹*minusOne⁻¹=1
    group
  rw [hp,SU2WilsonAssembly.Periodic.potential_one]

lemma minusField_nontrivial (n : ℕ) : centerField (minusField n)≠1 := by
  intro h
  have hh:=congrFun h ((0 : Site 4 n),0)
  exact minusOne_ne_one hh

lemma minusField_freeEnergy (n j : ℕ) (β α : ℝ) :
    generatedFreeEnergy n j β α (centerField (minusField n))=0 :=
  generatedFreeEnergy_flatCenter_zero n (minusField n) (minusField_flat n) j β α

lemma minusField_cycle_closed : endpoint (0 : Site 4 0) [0,0,0]=0 := by
  rw [endpoint_eq]
  funext μ
  by_cases h : μ=0
  · subst μ
    norm_num [step]
    exact ZMod.natCast_self 3
  · simp [step,h]

lemma minusField_cycle_nontrivial : walk (centerField (minusField 0)) (0 : Site 4 0) [0,0,0]≠1 := by
  have h : walk (centerField (minusField 0)) (0 : Site 4 0) [0,0,0]=minusOne := by
    change minusOne*(minusOne*(minusOne*1))=minusOne
    rw [mul_one,←mul_assoc,minusOne_mul_self,one_mul]
  rw [h]
  exact minusOne_ne_one


open WilsonBlockElimination

lemma expectation_fieldMul (n : ℕ) (B : Field n) (W F : C(Field n,ℝ))
    (hW : ∀U,W (U*B)=W U) :
    expectation volume W ⟨fun U=>F (U*B),F.continuous.comp (continuous_id.mul continuous_const)⟩=expectation volume W F := by
  let P:=W*F
  have hm:=field_mul_preserving B
  have hi:=integral_map_of_stronglyMeasurable (μ:=(volume : Measure (Field n))) hm.measurable P.continuous.stronglyMeasurable
  rw [hm.map_eq] at hi
  unfold expectation
  refine congrArg (fun z : ℝ => z / ∫ U, W U) ?_
  calc
    _=∫U : Field n,P (U*B) := by
      apply integral_congr_ae
      filter_upwards [] with U
      exact congrArg (fun x : ℝ=>x*F (U*B)) (hW U).symm
    _=_:=hi.symm

lemma map_normalizedLaw_fieldMul (n : ℕ) (B : Field n) (W : C(Field n,ℝ))
    (hW : ∀U,0<W U) (hinv : ∀U,W (U*B)=W U) :
    (normalizedLaw volume W).map (fun U=>U*B)=normalizedLaw volume W := by
  let := isProbabilityMeasure_normalizedLaw volume W hW
  have hc : Continuous (fun U : Field n=>U*B):=continuous_id.mul continuous_const
  let : IsProbabilityMeasure ((normalizedLaw volume W).map (fun U=>U*B)):=
    (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).mpr inferInstance
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map_of_stronglyMeasurable hc.measurable F.continuous.stronglyMeasurable]
  change (∫U : Field n,(⟨fun U=>F (U*B),F.continuous.comp hc⟩ : C(Field n,ℝ)) U ∂normalizedLaw volume W)=_
  rw [integral_normalizedLaw volume W hW]
  exact (expectation_fieldMul n B W ⟨F,F.continuous⟩ hinv).trans
    (integral_normalizedLaw volume W hW ⟨F,F.continuous⟩).symm

lemma chain_density_flatCenter (n : ℕ) (B : Link 4 n → Subgroup.center SU2)
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction n (centerField B)=0) (j : ℕ) (β α : ℝ) (V : Field n) :
    SU2WilsonAveragedChain.density n (α*β) (j+1) (wilsonDensity (scaleIndex n j) β) (V*centerField B)=
      SU2WilsonAveragedChain.density n (α*β) (j+1) (wilsonDensity (scaleIndex n j) β) V := by
  have h:=relativeDensity_flatCenter n B hB j β α V
  change _/(rho (α*β) (1:ℍ) 1)^linkCount n j=_/(rho (α*β) (1:ℍ) 1)^linkCount n j at h
  exact (div_left_inj' (pow_pos (rho_pos _ _ _) _).ne').mp h

lemma map_chainLaw_flatCenter (n : ℕ) (B : Link 4 n → Subgroup.center SU2)
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction n (centerField B)=0) (j : ℕ) (β α : ℝ) :
    (normalizedLaw volume (SU2WilsonAveragedChain.density n (α*β) (j+1)
      (wilsonDensity (scaleIndex n j) β))).map (fun V=>V*centerField B)=
        normalizedLaw volume (SU2WilsonAveragedChain.density n (α*β) (j+1)
          (wilsonDensity (scaleIndex n j) β)) :=
  map_normalizedLaw_fieldMul n (centerField B) _ (SU2WilsonAveragedChain.density_pos n (α*β) (j+1)
    _ (wilsonDensity_pos _ _)) (chain_density_flatCenter n B hB j β α)

lemma generatedFreeEnergy_flatCenter_gauge (n : ℕ) (B : Link 4 n → Subgroup.center SU2)
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction n (centerField B)=0) (j : ℕ) (β α : ℝ)
    (g : Site 4 n → SU2) :
    generatedFreeEnergy n j β α (WilsonDyadicGeometry.gaugeAct g (centerField B))=0 := by
  rw [SU2WilsonAveragedLimit.generatedFreeEnergy_gauge,generatedFreeEnergy_flatCenter_zero n B hB]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCenter
