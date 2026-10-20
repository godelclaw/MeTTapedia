import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCenter
/-!
# Exact movable seams for the averaged Wilson law

Every constant Cartan torus field is gauge equivalent to an explicit field
supported on coordinate seams. Its length-side winding Wilson paths have
exactly the original global holonomies. Seams can move without changing
the actual generated free energy, for all finite volumes and depths and
all real beta and alpha. Compatible frames at every scale preserve the
full normalized history cost; their actual product-Haar maps preserve measure.
The ordered link-product block appears only in flat background compatibility;
the implementing integration map remains the existing full-path average.

If the constant Cartan field's global holonomies are center-valued, its
identity-normalized generated free energy is exactly zero. The individual
links need not be center-valued. This is restricted to these constant
Cartan representatives and their gauge orbits; no classification of all
flat connections or sign for noncentral holonomies is asserted.

The charged site phases have unit norm. Away from the seams they
intertwine the actual covariant Maxwell curl and full translate average
with the identity-background operators. Every cell path is retained.
These exact identities do not establish a determinant sign or uniform
nonlinear finite-temperature entropy bound.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
noncomputable section
open Finset
open scoped Classical
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSeams
open StrongCouplingCrossing WilsonDyadicGeometry
variable {E F : Type*} [CommGroup E] [Group F]

lemma val_add_one (n : ℕ) (x : ZMod (n+3)) :
    (x+1).val=if x.val+1=n+3 then 0 else x.val+1 := by
  have : Fact (1<n+3):=⟨by omega⟩
  rw [ZMod.val_add,ZMod.val_one]
  by_cases hx : x.val+1=n+3
  · simp only [hx,Nat.mod_self,ite_true]
  · have hlt : x.val+1<n+3:=by have h:=x.val_lt;omega
    rw [Nat.mod_eq_of_lt hlt]
    simp only [hx,ite_false]

lemma pow_step (n : ℕ) (u : E) (x : ZMod (n+3)) :
    u^(x+1).val*(if x.val+1=n+3 then u^(n+3) else 1)=u^x.val*u := by
  rw [val_add_one]
  by_cases hx : x.val+1=n+3
  · simp only [hx,ite_true,pow_zero,one_mul]
    rw [←pow_succ,hx]
  · simp only [hx,ite_false,mul_one,pow_succ]

def phase {d n : ℕ} (u : Fin d → E) (x : Site d n) : E:=∏ν,(u ν)^(x ν).val

def seam {d n : ℕ} (u : Fin d → E) (l : Link d n) : E:=
  if (l.1 l.2).val+1=n+3 then (u l.2)^(n+3) else 1

lemma phase_step {d n : ℕ} (u : Fin d → E) (x : Site d n) (μ : Fin d) :
    phase u (x+step μ)*seam u (x,μ)=phase u x*u μ := by
  have hp (ν : Fin d) :
      (u ν)^((x+step μ : Site d n) ν).val*(if ν=μ then seam u (x,μ) else 1)=
        (u ν)^(x ν).val*(if ν=μ then u μ else 1) := by
    by_cases h : ν=μ
    · subst ν
      simpa only [Pi.add_apply,step,ite_true,seam] using pow_step n (u μ) (x μ)
    · simp [Pi.add_apply,step,h]
  have h:=congrArg (fun f : Fin d → E=>∏ν,f ν) (funext hp)
  simp only [Finset.prod_mul_distrib] at h
  simpa only [phase,Finset.prod_ite_eq',Finset.mem_univ,ite_true] using h

lemma gauge_seam {d n : ℕ} (u : Fin d → E) :
    gaugeAct (fun x : Site d n=>(phase u x)⁻¹) (seam u)=(fun l : Link d n=>u l.2) := by
  funext l
  change (phase u l.1)⁻¹*seam u l*((phase u (l.1+step l.2))⁻¹)⁻¹=u l.2
  rw [inv_inv]
  calc
    _=(phase u l.1)⁻¹*(phase u (l.1+step l.2)*seam u l):=by ac_rfl
    _=(phase u l.1)⁻¹*(phase u l.1*u l.2):=by rw [phase_step]
    _=_:=by group

lemma phase_double {d n : ℕ} (u v : Fin d → E) (hv : ∀μ,(v μ)^2=u μ) (x : Site d n) :
    phase v (doubleSite x)=phase u x := by
  simp only [phase,doubleSite,val_doubleCoordinate]
  apply prod_congr rfl
  intro μ _
  rw [pow_mul,hv]

lemma doubleSite_sub {d n : ℕ} (x y : Site d n) :
    doubleSite (x-y)=doubleSite x-doubleSite y := by
  funext μ
  exact map_sub (doubleCoordinate n) (x μ) (y μ)

lemma gauge_seamAt {d n : ℕ} (u : Fin d → E) (a : Site d n) :
    gaugeAct (fun x : Site d n=>(phase u (x-a))⁻¹)
      (fun l : Link d n=>seam u (l.1-a,l.2))=(fun l : Link d n=>u l.2) := by
  funext l
  have h:=congrFun (gauge_seam u) (l.1-a,l.2)
  have hx : l.1+step l.2-a=l.1-a+step l.2:=by abel
  simpa only [gaugeAct,hx] using h

open SU2WilsonAveragedPaths

lemma endpoint_winding (n : ℕ) (x : Site 4 n) (μ : Fin 4) :
    endpoint x (List.replicate (n+3) μ)=x := by
  rw [endpoint_eq,List.map_replicate,List.sum_replicate]
  have hz : (n+3) • (step μ : Site 4 n)=0 := by
    funext ν
    by_cases h : ν=μ
    · subst ν
      simp only [Pi.smul_apply,step,ite_true,nsmul_eq_mul,mul_one,Pi.zero_apply]
      exact ZMod.natCast_self (n+3)
    · simp [Pi.smul_apply,step,h]
  rw [hz,add_zero]

lemma walk_constant (n : ℕ) (u : Fin 4 → E) (x : Site 4 n) (μ : Fin 4) (k : ℕ) :
    walk (fun l : Link 4 n=>u l.2) x (List.replicate k μ)=(u μ)^k := by
  induction k generalizing x with
  | zero=>simp only [List.replicate_zero,walk,pow_zero]
  | succ k ih=>simp only [List.replicate_succ,walk,ih,pow_succ']

lemma seamAt_winding (n : ℕ) (u : Fin 4 → E) (a x : Site 4 n) (μ : Fin 4) :
    walk (fun l : Link 4 n=>seam u (l.1-a,l.2)) x (List.replicate (n+3) μ)=(u μ)^(n+3) := by
  have h:=congrArg (fun U : Link 4 n → E=>walk U x (List.replicate (n+3) μ)) (gauge_seamAt u a)
  rw [walk_gauge,endpoint_winding,walk_constant] at h
  simpa only [mul_right_comm,inv_inv,inv_mul_cancel,one_mul] using h

def chargePhase {d n : ℕ} (u : Fin d → E) (a x : Site d n) : E:=((phase u (x-a))⁻¹)^2

lemma phase_cellPoint {d n : ℕ} (v : Fin d → E) (x : Site d n) (ε : MaxwellAveragedBlock.Cell d) :
    phase v (MaxwellAveragedBlock.cellPoint x ε)=
      phase (fun μ=>(v μ)^2) x*(∏μ,(v μ)^(ε μ).val) := by
  simp only [phase,MaxwellAveragedBlock.val_cellPoint,pow_add,pow_mul,Finset.prod_mul_distrib]

lemma cellPoint_sub {d n : ℕ} (x a : Site d n) (ε : MaxwellAveragedBlock.Cell d) :
    MaxwellAveragedBlock.cellPoint x ε-doubleSite a=MaxwellAveragedBlock.cellPoint (x-a) ε := by
  funext μ
  simp only [MaxwellAveragedBlock.cellPoint,Pi.add_apply,doubleSite,Pi.sub_apply,map_sub]
  abel

lemma charge_cell {d n : ℕ} (u v : Fin d → E) (hv : ∀μ,(v μ)^2=u μ)
    (a x : Site d n) (ε : MaxwellAveragedBlock.Cell d) :
    (∏μ,((v μ)^2)^(ε μ).val)*chargePhase v (doubleSite a) (MaxwellAveragedBlock.cellPoint x ε)=
      chargePhase u a x := by
  have hp : (fun μ=>(v μ)^2)=u:=funext hv
  have hc : (∏μ,((v μ)^2)^(ε μ).val)=(∏μ,(v μ)^(ε μ).val)^2 := by
    rw [←Finset.prod_pow]
    apply prod_congr rfl
    intro μ _
    rw [←pow_mul,←pow_mul,Nat.mul_comm]
  simp only [chargePhase,cellPoint_sub,phase_cellPoint,hp]
  rw [hc]
  simp only [mul_inv_rev,mul_pow,inv_pow]
  group

lemma charge_step {d n : ℕ} (u : Fin d → E) (a x : Site d n) (μ : Fin d) :
    (u μ)^2*chargePhase u a (x+step μ)=chargePhase u a x*(seam u (x-a,μ))^2 := by
  have hx : x+step μ-a=x-a+step μ:=by abel
  have hp : phase u (x+step μ-a)=(phase u (x-a)*u μ)*(seam u (x-a,μ))⁻¹ := by
    calc
      _=(phase u (x+step μ-a)*seam u (x-a,μ))*(seam u (x-a,μ))⁻¹:=by group
      _=_:=by rw [hx,phase_step]
  simp only [chargePhase,hp,mul_inv_rev,inv_inv,mul_pow,inv_pow]
  calc
    _=((u μ)^2*((u μ)^2)⁻¹)*(((phase u (x-a))^2)⁻¹*(seam u (x-a,μ))^2):=by
      simp only [mul_assoc,mul_comm]
    _=_:=by rw [mul_inv_cancel,one_mul]

lemma charge_step_away {d n : ℕ} (u : Fin d → E) (a x : Site d n) (μ : Fin d)
    (hx : ((x-a) μ).val+1≠n+3) :
    (u μ)^2*chargePhase u a (x+step μ)=chargePhase u a x := by
  rw [charge_step]
  simp only [seam,hx,ite_false,one_pow,mul_one]

lemma gauge_map {G H : Type*} [Group G] [Group H] {d n : ℕ}
    (f : G →* H) (g : Site d n → G) (U : Link d n → G) :
    gaugeAct (fun x=>f (g x)) (fun e=>f (U e))=(fun e=>f (gaugeAct g U e)) := by
  funext e
  simp only [gaugeAct,map_mul,map_inv]

open SU2WilsonBlockPilot SU2WilsonAveragedCartanJets SU2WilsonAveragedBlock

def seamField (n : ℕ) (u : Fin 4 → Circle) : Field n:=fun e=>cartanHom (seam u e)
def constantField (n : ℕ) (u : Fin 4 → Circle) : Field n:=fun e=>cartanHom (u e.2)
def seamFrame (n : ℕ) (u : Fin 4 → Circle) : Site 4 n → SU2:=fun x=>cartanHom ((phase u x)⁻¹)

lemma gauge_seamField (n : ℕ) (u : Fin 4 → Circle) :
    gaugeAct (seamFrame n u) (seamField n u)=constantField n u := by
  change gaugeAct (fun x : Site 4 n=>cartanHom ((phase u x)⁻¹))
    (fun e=>cartanHom (seam u e))=constantField n u
  rw [gauge_map,gauge_seam]
  rfl

lemma constantField_flat (n : ℕ) (u : Fin 4 → Circle) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (constantField n u)=0 := by
  have h:=circleFamily_flat n (fun _=>u) 0
  exact h

lemma seamField_flat (n : ℕ) (u : Fin 4 → Circle) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (seamField n u)=0 := by
  have h:=SU2WilsonAssembly.ScaleTwo.totalAction_gauge n (seamFrame n u) (seamField n u)
  rw [gauge_seamField] at h
  exact h.symm.trans (constantField_flat n u)

lemma generatedFreeEnergy_seam (n j : ℕ) (β α : ℝ) (u : Fin 4 → Circle) :
    SU2WilsonAveragedLaplace.generatedFreeEnergy n j β α (seamField n u)=
      SU2WilsonAveragedLaplace.generatedFreeEnergy n j β α (constantField n u) := by
  have h:=SU2WilsonAveragedLimit.generatedFreeEnergy_gauge n j β α (seamFrame n u) (seamField n u)
  rw [gauge_seamField] at h
  exact h.symm

def centerSeam (n : ℕ) (u : Fin 4 → Circle)
    (hu : ∀μ,cartanHom ((u μ)^(n+3))∈Subgroup.center SU2) : Link 4 n → Subgroup.center SU2:=
  fun l=>if (l.1 l.2).val+1=n+3 then ⟨cartanHom ((u l.2)^(n+3)),hu l.2⟩ else 1

lemma centerSeam_coe (n : ℕ) (u : Fin 4 → Circle)
    (hu : ∀μ,cartanHom ((u μ)^(n+3))∈Subgroup.center SU2) :
    SU2WilsonAveragedCenter.centerField (centerSeam n u hu)=seamField n u := by
  funext l
  simp only [SU2WilsonAveragedCenter.centerField,centerSeam,seamField,seam]
  split_ifs <;> simp only [OneMemClass.coe_one,map_one]

lemma generatedFreeEnergy_centralHolonomy (n j : ℕ) (β α : ℝ) (u : Fin 4 → Circle)
    (hu : ∀μ,cartanHom ((u μ)^(n+3))∈Subgroup.center SU2) :
    SU2WilsonAveragedLaplace.generatedFreeEnergy n j β α (constantField n u)=0 := by
  rw [←generatedFreeEnergy_seam,←centerSeam_coe n u hu]
  apply SU2WilsonAveragedCenter.generatedFreeEnergy_flatCenter_zero
  rw [centerSeam_coe]
  exact seamField_flat n u

/-- Gauge transforms of the same Cartan representative have the same exact zero
free energy when its global holonomies are central. -/
lemma generatedFreeEnergy_centralHolonomy_gauge (n j : ℕ) (β α : ℝ)
    (u : Fin 4 → Circle) (hu : ∀μ,cartanHom ((u μ)^(n+3))∈Subgroup.center SU2)
    (g : Site 4 n → SU2) :
    SU2WilsonAveragedLaplace.generatedFreeEnergy n j β α (gaugeAct g (constantField n u))=0 := by
  rw [SU2WilsonAveragedLimit.generatedFreeEnergy_gauge,
    generatedFreeEnergy_centralHolonomy n j β α u hu]

lemma seamFrame_double (n : ℕ) (u v : Fin 4 → Circle) (hv : ∀μ,(v μ)^2=u μ) (x : Site 4 n) :
    seamFrame (doubleIndex n) v (doubleSite x)=seamFrame n u x := by
  change cartanHom ((phase v (doubleSite x))⁻¹)=cartanHom ((phase u x)⁻¹)
  rw [phase_double u v hv]

lemma seamField_inverse_frame (n : ℕ) (u : Fin 4 → Circle) :
    seamField n u=gaugeAct (seamFrame n u)⁻¹ (constantField n u) := by
  rw [←gauge_seamField n u]
  exact (SU2WilsonAveragedHaarFrames.gaugeAct_inv_cancel (seamFrame n u) (seamField n u)).symm

lemma block_constantField (n : ℕ) (u v : Fin 4 → Circle) (hv : ∀μ,(v μ)^2=u μ) :
    blockField (constantField (doubleIndex n) v)=constantField n u := by
  funext l
  change cartanHom (v l.2)*cartanHom (v l.2)=cartanHom (u l.2)
  rw [←cartanHom.map_mul,←pow_two,hv]

lemma block_seamField (n : ℕ) (u v : Fin 4 → Circle) (hv : ∀μ,(v μ)^2=u μ) :
    blockField (seamField (doubleIndex n) v)=seamField n u := by
  rw [seamField_inverse_frame (doubleIndex n) v,blockField_gaugeAct,block_constantField n u v hv]
  have hg : (fun x : Site 4 n=>(seamFrame (doubleIndex n) v)⁻¹ (doubleSite x))=(seamFrame n u)⁻¹ := by
    funext x
    simp only [Pi.inv_apply,seamFrame_double n u v hv]
  rw [hg,←seamField_inverse_frame n u]

open SU2WilsonAveragedHaarFrames SU2WilsonAveragedEntropy SU2WilsonAveragedLaplace

def seamFamily (n : ℕ) (b : ℕ → Fin 4 → Circle) : ∀k,Field (scaleIndex n k):=
  fun k=>seamField (scaleIndex n k) (b k)

def seamFrames (n : ℕ) (b : ℕ → Fin 4 → Circle) : ∀k,Site 4 (scaleIndex n k) → SU2:=
  fun k=>seamFrame (scaleIndex n k) (b k)

lemma seamFrames_compatible (n : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (k : ℕ) (x : Site 4 (scaleIndex n k)) :
    seamFrames n b (k+1) (doubleSite x)=seamFrames n b k x :=
  seamFrame_double (scaleIndex n k) (b k) (b (k+1)) (hb k) x

lemma seamFamily_compatible (n : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (k : ℕ) :
    blockField (seamFamily n b (k+1))=seamFamily n b k :=
  block_seamField (scaleIndex n k) (b k) (b (k+1)) (hb k)

lemma seamFamily_gauge (n : ℕ) (b : ℕ → Fin 4 → Circle) (k : ℕ) :
    gaugeAct (seamFrames n b k) (seamFamily n b k)=circleFamily n b k :=
  gauge_seamField (scaleIndex n k) (b k)

lemma historyCost_seams (n j : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (β α : ℝ) (h : History n j) :
    historyCost n j β α (circleFamily n b 0,historyGaugeAct n (seamFrames n b) j h)=
      historyCost n j β α (seamFamily n b 0,h) := by
  have hg:=historyCost_gauge n j (seamFrames n b) (seamFrames_compatible n b hb) β α (seamFamily n b 0) h
  rw [seamFamily_gauge] at hg
  exact hg

open MeasureTheory
lemma historyGaugeAct_preserving (n : ℕ) (G : ∀k,Site 4 (scaleIndex n k) → SU2) :
    ∀j,MeasurePreserving (historyGaugeAct n G j) (historyMeasure n j) (historyMeasure n j) := by
  intro j
  induction j with
  | zero=>convert! SU2WilsonAveragedGauge.measurePreserving_gaugeAct (G 1) using 1
  | succ j ih=>exact (SU2WilsonAveragedGauge.measurePreserving_gaugeAct (G (j+2))).prod ih

def seamAtField (n : ℕ) (u : Fin 4 → Circle) (a : Site 4 n) : Field n:=
  fun l=>cartanHom (seam u (l.1-a,l.2))

def seamAtFrame (n : ℕ) (u : Fin 4 → Circle) (a : Site 4 n) : Site 4 n → SU2:=
  fun x=>cartanHom ((phase u (x-a))⁻¹)

lemma gauge_seamAtField (n : ℕ) (u : Fin 4 → Circle) (a : Site 4 n) :
    gaugeAct (seamAtFrame n u a) (seamAtField n u a)=constantField n u := by
  change gaugeAct (fun x : Site 4 n=>cartanHom ((phase u (x-a))⁻¹))
    (fun l=>cartanHom (seam u (l.1-a,l.2)))=constantField n u
  rw [gauge_map,gauge_seamAt]
  rfl

lemma generatedFreeEnergy_seamAt (n j : ℕ) (β α : ℝ) (u : Fin 4 → Circle) (a : Site 4 n) :
    generatedFreeEnergy n j β α (seamAtField n u a)=generatedFreeEnergy n j β α (constantField n u) := by
  have h:=SU2WilsonAveragedLimit.generatedFreeEnergy_gauge n j β α (seamAtFrame n u a) (seamAtField n u a)
  rw [gauge_seamAtField] at h
  exact h.symm

lemma generatedFreeEnergy_seam_movable (n j : ℕ) (β α : ℝ) (u : Fin 4 → Circle) (a a' : Site 4 n) :
    generatedFreeEnergy n j β α (seamAtField n u a)=generatedFreeEnergy n j β α (seamAtField n u a') := by
  rw [generatedFreeEnergy_seamAt,generatedFreeEnergy_seamAt]

lemma seamAtField_away (n : ℕ) (u : Fin 4 → Circle) (a : Site 4 n) (l : Link 4 n)
    (hl : ((l.1-a) l.2).val+1≠n+3) : seamAtField n u a l=1 := by
  simp only [seamAtField,seam,hl,ite_false,map_one]

lemma seamAtField_winding (n : ℕ) (u : Fin 4 → Circle) (a x : Site 4 n) (μ : Fin 4) :
    walk (seamAtField n u a) x (List.replicate (n+3) μ)=cartanHom ((u μ)^(n+3)) := by
  change walk (fun l : Link 4 n=>cartanHom (seam u (l.1-a,l.2))) x (List.replicate (n+3) μ)=_
  rw [SU2WilsonAveragedCenter.walk_map,seamAt_winding]

lemma seamAtFrame_double (n : ℕ) (u v : Fin 4 → Circle) (hv : ∀μ,(v μ)^2=u μ)
    (a x : Site 4 n) :
    seamAtFrame (doubleIndex n) v (doubleSite a) (doubleSite x)=seamAtFrame n u a x := by
  change cartanHom ((phase v (doubleSite x-doubleSite a))⁻¹)=cartanHom ((phase u (x-a))⁻¹)
  rw [←doubleSite_sub,phase_double u v hv]

def seamAtFrames (n : ℕ) (b : ℕ → Fin 4 → Circle) (a : Site 4 n) :
    ∀k,Site 4 (scaleIndex n k) → SU2:=fun k=>seamAtFrame (scaleIndex n k) (b k) (scaleSite n k a)

lemma seamAtFrames_compatible (n : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (a : Site 4 n) (k : ℕ) (x : Site 4 (scaleIndex n k)) :
    seamAtFrames n b a (k+1) (doubleSite x)=seamAtFrames n b a k x :=
  seamAtFrame_double (scaleIndex n k) (b k) (b (k+1)) (hb k) (scaleSite n k a) x

lemma historyCost_seamsAt (n j : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (a : Site 4 n) (β α : ℝ) (h : History n j) :
    historyCost n j β α (constantField n (b 0),historyGaugeAct n (seamAtFrames n b a) j h)=
      historyCost n j β α (seamAtField n (b 0) a,h) := by
  have hg:=historyCost_gauge n j (seamAtFrames n b a) (seamAtFrames_compatible n b hb a) β α (seamAtField n (b 0) a) h
  change historyCost n j β α
    (gaugeAct (seamAtFrame n (b 0) a) (seamAtField n (b 0) a),historyGaugeAct n (seamAtFrames n b a) j h)=_ at hg
  rw [gauge_seamAtField] at hg
  exact hg

def charge (n : ℕ) (u : Fin 4 → Circle) (a x : Site 4 n) : ℂ:=(chargePhase u a x:Circle)

lemma charge_norm (n : ℕ) (u : Fin 4 → Circle) (a x : Site 4 n) : ‖charge n u a x‖=1 :=
  (chargePhase u a x).norm_coe

lemma charge_step_complex (n : ℕ) (u : Fin 4 → Circle) (a x : Site 4 n) (μ : Fin 4)
    (hx : ((x-a) μ).val+1≠n+3) :
    (u μ:ℂ)^2*charge n u a (x+step μ)=charge n u a x := by
  have h:=congrArg (fun c : Circle=>(c:ℂ)) (charge_step_away u a x μ hx)
  simpa only [charge,Circle.coe_mul,Circle.coe_pow] using h

lemma charge_cell_complex (n : ℕ) (u v : Fin 4 → Circle) (hv : ∀μ,(v μ)^2=u μ)
    (a x : Site 4 n) (ε : MaxwellAveragedBlock.Cell 4) :
    MaxwellAveragedBackground.cellPhase (fun μ=>(v μ:ℂ)^2) ε*
      charge (doubleIndex n) v (doubleSite a) (MaxwellAveragedBlock.cellPoint x ε)=charge n u a x := by
  have h:=congrArg (fun c : Circle=>(c:ℂ)) (charge_cell u v hv a x ε)
  have hp : ((∏μ : Fin 4,((v μ)^2)^(ε μ).val : Circle):ℂ)=
      ∏μ : Fin 4,((((v μ)^2)^(ε μ).val):ℂ) :=
    map_prod Circle.coeHom (fun μ=>((v μ)^2)^(ε μ).val) (univ : Finset (Fin 4))
  simp only [Circle.coe_mul] at h
  rw [hp] at h
  simpa only [charge,MaxwellAveragedBackground.cellPhase,Circle.coe_pow] using h

lemma curl_charge_away (n : ℕ) (u : Fin 4 → Circle) (a x : Site 4 n)
    (A : Link 4 n → ℂ) (μ ν : Fin 4)
    (hμ : ((x-a) μ).val+1≠n+3) (hν : ((x-a) ν).val+1≠n+3) :
    MaxwellAveragedBackground.curlAt (fun κ=>(u κ:ℂ)^2)
      (fun l=>charge n u a l.1*A l) x μ ν=
        charge n u a x*MaxwellAveragedBackground.curlAt (fun _=>1) A x μ ν := by
  simp only [MaxwellAveragedBackground.curlAt,one_mul]
  rw [←mul_assoc ((u μ:ℂ)^2),←mul_assoc ((u ν:ℂ)^2),
    charge_step_complex n u a x μ hμ,charge_step_complex n u a x ν hν]
  ring

lemma fine_cell_away (n : ℕ) (a x : Site 4 n) (ε : MaxwellAveragedBlock.Cell 4) (μ : Fin 4)
    (hx : ((x-a) μ).val+1≠n+3) :
    ((MaxwellAveragedBlock.cellPoint x ε-doubleSite a) μ).val+1≠doubleIndex n+3 := by
  rw [cellPoint_sub,MaxwellAveragedBlock.val_cellPoint]
  have hval:=((x-a) μ).val_lt
  have hε:=(ε μ).isLt
  dsimp only [doubleIndex]
  omega

lemma block_charge_away (n : ℕ) (u v : Fin 4 → Circle) (hv : ∀μ,(v μ)^2=u μ)
    (a : Site 4 n) (A : Link 4 (doubleIndex n) → ℂ) (l : Link 4 n)
    (hl : ((l.1-a) l.2).val+1≠n+3) :
    MaxwellAveragedBackground.block (fun μ=>(v μ:ℂ)^2)
      (fun e=>charge (doubleIndex n) v (doubleSite a) e.1*A e) l=
        charge n u a l.1*MaxwellAveragedBackground.block (fun _=>1) A l := by
  have he (ε : MaxwellAveragedBlock.Cell 4) :
      MaxwellAveragedBackground.cellPhase (fun μ=>(v μ:ℂ)^2) ε*
        (charge (doubleIndex n) v (doubleSite a) (MaxwellAveragedBlock.cellPoint l.1 ε)*A (MaxwellAveragedBlock.cellPoint l.1 ε,l.2)+
          (v l.2:ℂ)^2*(charge (doubleIndex n) v (doubleSite a) (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2)*
            A (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2)))=
        charge n u a l.1*(A (MaxwellAveragedBlock.cellPoint l.1 ε,l.2)+A (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2)) := by
    rw [←mul_assoc ((v l.2:ℂ)^2),charge_step_complex (doubleIndex n) v (doubleSite a)
      (MaxwellAveragedBlock.cellPoint l.1 ε) l.2 (fine_cell_away n a l.1 ε l.2 hl)]
    rw [←mul_add,←mul_assoc,charge_cell_complex n u v hv a l.1 ε]
  unfold MaxwellAveragedBackground.block
  simp_rw [he]
  simp only [MaxwellAveragedBackground.cellPhase,one_pow,Finset.prod_const_one,one_mul,←mul_sum]
  ring

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSeams
