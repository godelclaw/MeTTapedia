import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussian
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# The actual one-step Wilson Haar tangent in finite momentum coordinates

The periodic parity-cell geometry gives the exact ordered curl and all
sixteen phased translate paths, including the coarse seam phase. Fixing
the fifteen cell-tree links leaves exactly 49 free directions. An explicit
equivalence identifies these with the actual rooted Haar tangent indices.

The complete finite character basis gives an invertible Fourier transform,
its exact inverse and counting-measure Parseval identities. These identify
the full one-step charged Wilson tangent as a sum of cell quadratic forms.
For positive alpha and a compatible constant Cartan root family, every
49-dimensional cell Gram matrix is positive definite, with the rate
`2 * fixedNoiseRate alpha 0 / pi^2` before volume, momentum and background.

A common linear Fourier change of real Haar coordinates has a positive
finite scalar factor, proved by Haar uniqueness; that same factor cancels
between backgrounds. The actual one-step Haar tangent ratio is therefore
the complete finite product of cell determinant ratios. No extra Jacobian
or missing-mode premise is supplied. Torus momenta enumerate all characters.

The multi-step Schur recursion, explicit momentum aliases and all its
conditional determinant factors are identified in `SU2WilsonAveragedAlias`.
The determinant sign and a volume-uniform relative finite-beta error remain
additional obligations. The free-energy limit here fixes volume first.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical ComplexOrder Matrix Topology
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedFourier
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock

/-- Advancing in a parity cell, with wrapping recorded separately on the coarse torus. -/
def flip (ε : Cell.Corner) (μ : Fin 4) : Cell.Corner:=Function.update ε μ (ε μ+1)

lemma parity_add_step (n : ℕ) (x : Site 4 (doubleIndex n)) (μ : Fin 4) :
    parity (x+step μ)=flip (parity x) μ := by
  funext ν
  by_cases hv : ν=μ
  · subst ν
    apply Fin.ext
    have hd : 2∣doubleIndex n+3:=by dsimp [doubleIndex];omega
    have hL : 1<doubleIndex n+3:=by dsimp [doubleIndex];omega
    have : Fact (1<doubleIndex n+3):=⟨hL⟩
    simp only [parity,flip,Function.update_self,Pi.add_apply,step,ite_true,
      ZMod.val_add,ZMod.val_one,Fin.val_add,Fin.val_one]
    rw [Nat.mod_mod_of_dvd _ hd]
    omega
  · rw [parity_add_step_of_ne x μ ν hv]
    simp only [flip,Function.update_of_ne hv]

def wrap {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ε : Cell.Corner) (μ : Fin 4) : ℂ:=
  if ε μ=1 then ψ (step μ) else 1

def amplitude {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (a : Cell.Corner → Fin 4 → ℂ)
    (e : Link 4 (doubleIndex n)) : ℂ:=ψ (lowerSite e.1)*a (parity e.1) e.2

lemma amplitude_shift {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (a : Cell.Corner → Fin 4 → ℂ)
    (x : Site 4 (doubleIndex n)) (μ ν : Fin 4) :
    amplitude ψ a (x+step μ,ν)=ψ (lowerSite x)*wrap ψ (parity x) μ*a (flip (parity x) μ) ν := by
  simp only [amplitude,lowerSite_add_step,parity_add_step,AddChar.map_add_eq_mul,wrap]
  split_ifs <;> simp only [AddChar.map_zero_eq_one,mul_one,mul_assoc]

def cellCurl {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (a : Cell.Corner → Fin 4 → ℂ) (ε : Cell.Corner) (μ ν : Fin 4) : ℂ:=
  a ε μ+ζ μ*wrap ψ ε μ*a (flip ε μ) ν-ζ ν*wrap ψ ε ν*a (flip ε ν) μ-a ε ν

/-- Exact local ordered-plaquette symbol, with the coarse seam phase kept. -/
theorem curl_amplitude {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (a : Cell.Corner → Fin 4 → ℂ) (x : Site 4 (doubleIndex n)) (μ ν : Fin 4) :
    MaxwellAveragedBackground.curlAt ζ (amplitude ψ a) x μ ν=
      ψ (lowerSite x)*cellCurl ψ ζ a (parity x) μ ν := by
  rw [MaxwellAveragedBackground.curlAt,amplitude_shift,amplitude_shift]
  simp only [amplitude,cellCurl]
  ring

lemma cellPoint_eq_embed {n : ℕ} (x : Site 4 n) (ε : Cell.Corner) :
    MaxwellAveragedBlock.cellPoint x ε=embed x (Cell.corner ε) := by
  funext μ
  change doubleCoordinate n (x μ)+(↑(ε μ).val : ZMod (doubleIndex n+3))=
    doubleCoordinate n (x μ)+(↑(Cell.corner ε μ).val : ZMod (doubleIndex n+3))
  rw [Cell.corner_apply]

lemma lowerSite_cellPoint {n : ℕ} (x : Site 4 n) (ε : Cell.Corner) :
    lowerSite (MaxwellAveragedBlock.cellPoint x ε)=x := by
  rw [cellPoint_eq_embed,embed_corner_lowerSite]

lemma parity_cellPoint {n : ℕ} (x : Site 4 n) (ε : Cell.Corner) :
    parity (MaxwellAveragedBlock.cellPoint x ε)=ε := by
  rw [cellPoint_eq_embed,embed_corner_parity]

lemma amplitude_cellPoint {n : ℕ} (ψ : AddChar (Site 4 n) ℂ)
    (a : Cell.Corner → Fin 4 → ℂ) (x : Site 4 n) (ε : Cell.Corner) (μ : Fin 4) :
    amplitude ψ a (MaxwellAveragedBlock.cellPoint x ε,μ)=ψ x*a ε μ := by
  rw [amplitude,lowerSite_cellPoint,parity_cellPoint]

def cellBlock {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (a : Cell.Corner → Fin 4 → ℂ) (μ : Fin 4) : ℂ:=
  (1/16:ℂ)*∑ε : Cell.Corner,MaxwellAveragedBackground.cellPhase ζ ε*
    (a ε μ+ζ μ*wrap ψ ε μ*a (flip ε μ) μ)

/-- All sixteen translated paths, with every background and seam phase, form this local block. -/
theorem block_amplitude {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (a : Cell.Corner → Fin 4 → ℂ) (x : Site 4 n) (μ : Fin 4) :
    MaxwellAveragedBackground.block ζ (amplitude ψ a) (x,μ)=ψ x*cellBlock ψ ζ a μ := by
  simp only [MaxwellAveragedBackground.block,amplitude_shift,lowerSite_cellPoint,
    parity_cellPoint,amplitude_cellPoint,cellBlock]
  calc
    _=(1/16:ℂ)*∑ε : Cell.Corner,ψ x*(MaxwellAveragedBackground.cellPhase ζ ε*
        (a ε μ+ζ μ*wrap ψ ε μ*a (flip ε μ) μ)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro ε _
      ring
    _=_ := by rw [←Finset.mul_sum];ring

def cellEnergy {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (a : Cell.Corner → Fin 4 → ℂ) : ℝ:=
  ∑ε : Cell.Corner,∑p : Plane 4,‖cellCurl ψ ζ a ε p.1.1 p.1.2‖^2

/-- An exact finite-cell Maxwell energy, before restricting free directions or taking determinants. -/
theorem energy_amplitude {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (a : Cell.Corner → Fin 4 → ℂ) :
    MaxwellAveragedBackground.energy ζ (amplitude ψ a)=
      Fintype.card (Site 4 n)*cellEnergy ψ ζ a := by
  unfold MaxwellAveragedBackground.energy
  rw [Fintype.sum_prod_type,←Equiv.sum_comp (siteEquiv n)]
  simp only [siteEquiv,Equiv.coe_fn_mk,Fintype.sum_prod_type]
  simp_rw [curl_amplitude,embed_corner_lowerSite,embed_corner_parity,norm_mul,AddChar.norm_apply,one_mul]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  rfl

open SU2WilsonAveragedRooted SU2WilsonAveragedHaarFrames WilsonBlockGauge

/-- The tree condition depends only on the parity cell and direction. -/
def IsCellTree (e : Cell.Corner × Fin 4) : Prop:=
  e.1 e.2=0 ∧ ∀ν : Fin 4,e.2<ν → e.1 ν=0

instance cellTreeDecidable : DecidablePred IsCellTree:=fun e=>by
  unfold IsCellTree
  infer_instance

abbrev FreeCell:={e : Cell.Corner × Fin 4 // ¬IsCellTree e}

lemma freeCell_card : Fintype.card FreeCell=49 := by decide

def rootTag (n : ℕ) : RootIndex n → (Link 4 n ⊕ Link 4 n) ⊕ UnusedLink 4 n
  | .inl l=>.inl (.inr l)
  | .inr i=>.inr i.val

lemma rootTag_injective (n : ℕ) : Function.Injective (rootTag n) := by
  intro a b h
  cases a <;> cases b <;> simp_all only [rootTag,Sum.inl.injEq,Sum.inr.injEq,
    Sum.inl_ne_inr,Sum.inr_ne_inl,Subtype.val_inj]

lemma freeEdge_eq_tag (n : ℕ) (i : RootIndex n) : freeEdge n i=blockIndexEquiv 4 n (rootTag n i) := by
  cases i <;> simp only [freeEdge,rootTag,blockIndexEquiv_second,blockIndexEquiv_unused]

lemma freeEdge_injective (n : ℕ) : Function.Injective (freeEdge n) := by
  intro a b h
  rw [freeEdge_eq_tag,freeEdge_eq_tag] at h
  exact rootTag_injective n ((blockIndexEquiv 4 n).injective h)

lemma freeEdge_not_tree (n : ℕ) (i : RootIndex n) : ¬IsTree (freeEdge n i) := by
  cases i with
  | inl l=>exact not_isTree_second l
  | inr i=>exact i.property

lemma freeEdge_surjective (n : ℕ) (e : Link 4 (doubleIndex n)) (he : ¬IsTree e) :
    ∃i : RootIndex n,freeEdge n i=e := by
  obtain ⟨s,rfl⟩:=(blockIndexEquiv 4 n).surjective e
  rcases s with (l|l)|i
  · exact False.elim (he (by simpa only [blockIndexEquiv_first] using isTree_first l))
  · exact ⟨.inl l,(blockIndexEquiv_second l).symm⟩
  · refine ⟨.inr ⟨i,?_⟩,?_⟩
    · simpa only [blockIndexEquiv_unused] using he
    · simp only [freeEdge,blockIndexEquiv_unused]

def rootFreeEquiv (n : ℕ) : RootIndex n ≃ {e : Link 4 (doubleIndex n) // ¬IsTree e}:=
  Equiv.ofBijective (fun i=>⟨freeEdge n i,freeEdge_not_tree n i⟩) ⟨
    fun a b h=>freeEdge_injective n (congrArg Subtype.val h),
    fun e=>by
      obtain ⟨i,hi⟩:=freeEdge_surjective n e.val e.property
      exact ⟨i,Subtype.ext hi⟩⟩

def freeCellEquiv (n : ℕ) : {e : Link 4 (doubleIndex n) // ¬IsTree e} ≃ Site 4 n × FreeCell where
  toFun e:=(lowerSite e.val.1,⟨(parity e.val.1,e.val.2),e.property⟩)
  invFun p:=⟨(MaxwellAveragedBlock.cellPoint p.1 p.2.val.1,p.2.val.2),by
    simpa only [IsCellTree,IsTree,parity_cellPoint] using p.2.property⟩
  left_inv e:=by
    apply Subtype.ext
    change (MaxwellAveragedBlock.cellPoint (lowerSite e.val.1) (parity e.val.1),e.val.2)=e.val
    apply Prod.ext
    · rw [cellPoint_eq_embed,embed_lowerSite_parity]
    · rfl
  right_inv p:=by
    apply Prod.ext
    · exact lowerSite_cellPoint p.1 p.2.val.1
    · apply Subtype.ext
      exact Prod.ext (parity_cellPoint p.1 p.2.val.1) rfl

/-- Exactly 49 free directions per cell, without dropping a physical direction. -/
def rootCellEquiv (n : ℕ) : RootIndex n ≃ Site 4 n × FreeCell:=
  (rootFreeEquiv n).trans (freeCellEquiv n)

open SU2WilsonAveragedCartanJets

/-- Free amplitudes vanish on the actual tree, and have no other missing directions. -/
lemma extendFree_restrict {W : Type*} [Zero W] (n : ℕ) (A : Link 4 (doubleIndex n) → W)
    (hA : ∀e,IsTree e → A e=0) :
    extendFree n (fun i=>A (freeEdge n i))=A := by
  funext e
  obtain ⟨s,rfl⟩:=(blockIndexEquiv 4 n).surjective e
  rw [extendFree_index]
  rcases s with (l|l)|i
  · exact (hA _ (by simpa only [blockIndexEquiv_first] using isTree_first l)).symm
  · simp only [freeEdge,blockIndexEquiv_second]
  · dsimp only
    split_ifs with hi
    · exact (hA _ (by simpa only [blockIndexEquiv_unused] using hi)).symm
    · simp only [freeEdge,blockIndexEquiv_unused]

def freeProfile (a : FreeCell → ℂ) (ε : Cell.Corner) (μ : Fin 4) : ℂ:=
  if h : IsCellTree (ε,μ) then 0 else a ⟨(ε,μ),h⟩

lemma freeProfile_tree (a : FreeCell → ℂ) (ε : Cell.Corner) (μ : Fin 4)
    (h : IsCellTree (ε,μ)) : freeProfile a ε μ=0 := by
  simp only [freeProfile,dite_eq_left h]

/-- This Bloch field is genuinely in the actual rooted free-coordinate sector. -/
lemma amplitude_freeProfile_tree {n : ℕ} (ψ : AddChar (Site 4 n) ℂ)
    (a : FreeCell → ℂ) (e : Link 4 (doubleIndex n)) (he : IsTree e) :
    amplitude ψ (freeProfile a) e=0 := by
  have ht : IsCellTree (parity e.1,e.2):=he
  rw [amplitude,freeProfile_tree a (parity e.1) e.2 ht,mul_zero]

def modeNoise {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (a : FreeCell → ℂ) : RootIndex n → ℂ:=
  fun i=>amplitude ψ (freeProfile a) (freeEdge n i)

/-- Restricting and extending the mode gives exactly the physical amplitude. -/
theorem extendFree_modeNoise {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (a : FreeCell → ℂ) :
    extendFree n (modeNoise ψ a)=amplitude ψ (freeProfile a) :=
  extendFree_restrict n _ (amplitude_freeProfile_tree ψ a)

/-- Changing only coordinates: cell location and all 49 actual free directions. -/
def cellCoordinateEquiv (n : ℕ) : (RootIndex n → ℂ) ≃ₗ[ℂ] (FreeCell → Site 4 n → ℂ):=
  (LinearEquiv.piCongrLeft ℂ (fun _ : FreeCell × Site 4 n=>ℂ)
    ((rootCellEquiv n).trans (Equiv.prodComm _ _))).trans
      (LinearEquiv.curry ℂ ℂ FreeCell (Site 4 n))

/-- Exact finite Fourier coordinates on every actual free cell variable. -/
def fourierEquiv (n : ℕ) :
    (RootIndex n → ℂ) ≃ₗ[ℂ] (AddChar (Site 4 n) ℂ × FreeCell → ℂ):=
  (cellCoordinateEquiv n).trans
    ((LinearEquiv.piCongrRight (fun _ : FreeCell=>(AddChar.complexBasis (Site 4 n)).equivFun)).trans
      (((LinearEquiv.curry ℂ ℂ FreeCell (AddChar (Site 4 n) ℂ)).symm).trans
        (LinearEquiv.piCongrLeft ℂ (fun _ : AddChar (Site 4 n) ℂ × FreeCell=>ℂ) (Equiv.prodComm _ _))))

lemma cellCoordinateEquiv_apply (n : ℕ) (A : RootIndex n → ℂ) (e : FreeCell) (x : Site 4 n) :
    cellCoordinateEquiv n A e x=A ((rootCellEquiv n).symm (x,e)) := by
  simp [cellCoordinateEquiv,LinearEquiv.piCongrLeft,LinearEquiv.piCongrLeft']

lemma fourierEquiv_apply (n : ℕ) (A : RootIndex n → ℂ) (ψ : AddChar (Site 4 n) ℂ) (e : FreeCell) :
    fourierEquiv n A (ψ,e)=(AddChar.complexBasis (Site 4 n)).equivFun
      (fun x=>A ((rootCellEquiv n).symm (x,e))) ψ := by
  have he : cellCoordinateEquiv n A e=(fun x=>A ((rootCellEquiv n).symm (x,e))):=
    funext (cellCoordinateEquiv_apply n A e)
  simp [fourierEquiv,LinearEquiv.piCongrLeft,LinearEquiv.piCongrLeft',he]

lemma fourierInverse_cell (n : ℕ) (c : AddChar (Site 4 n) ℂ × FreeCell → ℂ) (e : FreeCell) :
    cellCoordinateEquiv n ((fourierEquiv n).symm c) e=
      (AddChar.complexBasis (Site 4 n)).equivFun.symm (fun ψ=>c (ψ,e)) := by
  apply (AddChar.complexBasis (Site 4 n)).equivFun.injective
  funext ψ
  rw [LinearEquiv.apply_symm_apply]
  have h:=fourierEquiv_apply n ((fourierEquiv n).symm c) ψ e
  rw [LinearEquiv.apply_symm_apply] at h
  have he : cellCoordinateEquiv n ((fourierEquiv n).symm c) e=
      (fun x=>(fourierEquiv n).symm c ((rootCellEquiv n).symm (x,e))):=
    funext (cellCoordinateEquiv_apply n ((fourierEquiv n).symm c) e)
  rw [he]
  exact h.symm

/-- The inverse Fourier map reconstructs every actual free coordinate. -/
lemma fourierInverse_apply (n : ℕ) (c : AddChar (Site 4 n) ℂ × FreeCell → ℂ)
    (x : Site 4 n) (e : FreeCell) :
    (fourierEquiv n).symm c ((rootCellEquiv n).symm (x,e))=
      ∑ψ : AddChar (Site 4 n) ℂ,ψ x*c (ψ,e) := by
  have h:=congrFun (fourierInverse_cell n c e) x
  rw [cellCoordinateEquiv_apply,Module.Basis.equivFun_symm_apply] at h
  simpa only [Fintype.sum_apply,Pi.smul_apply,AddChar.complexBasis_apply,smul_eq_mul,mul_comm] using h

lemma sum_star_char {G : Type*} [AddCommGroup G] [Fintype G]
    (ψ χ : AddChar G ℂ) :
    (∑x : G,star (ψ x)*χ x)=if ψ=χ then (Fintype.card G:ℂ) else 0 := by
  have h:=AddChar.wInner_cWeight_eq_boole ψ χ
  simp only [RCLike.wInner_cWeight_eq_expect,RCLike.inner_apply',Fintype.expect_eq_sum_div_card] at h
  have hn : (Fintype.card G:ℂ)≠0:=Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  split_ifs with he
  · rw [ite_eq_left he] at h
    simpa only [Complex.star_def,one_mul] using (div_eq_iff hn).mp h
  · rw [ite_eq_right he] at h
    simpa only [Complex.star_def,zero_mul] using (div_eq_iff hn).mp h

/-- The complete one-step charged quadratic symbol on all 49 actual free directions. -/
def cellAction {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (α : ℝ) (a : FreeCell → ℂ) : ℝ:=
  (1/2:ℝ)*(cellEnergy ψ ζ (freeProfile a)+
    α*∑μ : Fin 4,‖cellBlock ψ ζ (freeProfile a) μ‖^2)

theorem chargedTangentAction_mode {n : ℕ} (ψ : AddChar (Site 4 n) ℂ)
    (u : ℕ → Fin 4 → ℂ) (hu : ∀k μ,‖u k μ‖=1) (α : ℝ) (a : FreeCell → ℂ) :
    chargedTangentAction n 0 α u (modeNoise ψ a)=
      Fintype.card (Site 4 n)*cellAction ψ (fun μ=>(u 1 μ)^2) α a := by
  have hm:=chargedMismatch_eq_unanchored n 0 u hu (modeNoise ψ a)
  have hf : finestAmplitude n 0 (modeNoise ψ a)=amplitude ψ (freeProfile a):=
    extendFree_modeNoise ψ a
  unfold chargedTangentAction
  change (1/2:ℝ)*(MaxwellAveragedBackground.energy (fun μ=>(u 1 μ)^2)
    (finestAmplitude n 0 (modeNoise ψ a))+α*chargedMismatch n 0 u (modeNoise ψ a))=_
  rw [hm,hf,energy_amplitude]
  change (1/2:ℝ)*(Fintype.card (Site 4 n)*cellEnergy ψ (fun μ=>(u 1 μ)^2) (freeProfile a)+
    α*∑l : Link 4 n,‖0-MaxwellAveragedBackground.block (fun μ=>(u 1 μ)^2)
      (amplitude ψ (freeProfile a)) l‖^2)=_
  rw [Fintype.sum_prod_type]
  simp_rw [zero_sub,norm_neg,block_amplitude,norm_mul,AddChar.norm_apply,one_mul]
  simp only [sum_const,card_univ,nsmul_eq_mul,cellAction]
  ring

/-- Finite Fourier orthogonality, retaining its counting-measure normalization. -/
lemma sum_star_synthesis {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : AddChar G ℂ → ℂ) :
    (∑x : G,star (∑ψ : AddChar G ℂ,ψ x*f ψ)*(∑χ : AddChar G ℂ,χ x*g χ))=
      (Fintype.card G:ℂ)*∑ψ : AddChar G ℂ,star (f ψ)*g ψ := by
  calc
    _=∑χ : AddChar G ℂ,∑ψ : AddChar G ℂ,(∑x : G,star (ψ x)*χ x)*star (f ψ)*g χ := by
      simp only [star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro χ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ψ _
      apply Finset.sum_congr rfl
      intro x _
      ring
    _=_ := by
      simp only [sum_star_char,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ψ _
      ring

lemma cast_norm_sq (z : ℂ) : ((‖z‖^2:ℝ):ℂ)=star z*z := by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  rfl

/-- Parseval on the actual finite coarse torus; no continuum momentum measure is used. -/
lemma sum_norm_synthesis {G : Type*} [AddCommGroup G] [Fintype G]
    (f : AddChar G ℂ → ℂ) :
    (∑x : G,‖∑ψ : AddChar G ℂ,ψ x*f ψ‖^2)=
      (Fintype.card G:ℝ)*∑ψ : AddChar G ℂ,‖f ψ‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast]
  simp_rw [cast_norm_sq]
  exact sum_star_synthesis f f

lemma sum_norm_synthesis_vector {G ρ : Type*} [AddCommGroup G] [Fintype G] [Fintype ρ]
    (f : AddChar G ℂ → ρ → ℂ) :
    (∑x : G,∑r : ρ,‖∑ψ : AddChar G ℂ,ψ x*f ψ r‖^2)=
      (Fintype.card G:ℝ)*∑ψ : AddChar G ℂ,∑r : ρ,‖f ψ r‖^2 := by
  rw [Finset.sum_comm]
  simp_rw [sum_norm_synthesis]
  rw [←Finset.mul_sum,Finset.sum_comm]

lemma rootCellEquiv_apply (n : ℕ) (i : RootIndex n) :
    rootCellEquiv n i=(lowerSite (freeEdge n i).1,
      ⟨(parity (freeEdge n i).1,(freeEdge n i).2),freeEdge_not_tree n i⟩) := rfl

lemma modeNoise_rootCell {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (a : FreeCell → ℂ)
    (x : Site 4 n) (e : FreeCell) :
    modeNoise ψ a ((rootCellEquiv n).symm (x,e))=ψ x*a e := by
  let i:=(rootCellEquiv n).symm (x,e)
  have h:rootCellEquiv n i=(x,e):=(rootCellEquiv n).apply_symm_apply (x,e)
  rw [rootCellEquiv_apply] at h
  have hx:=congrArg Prod.fst h
  have he:=congrArg Prod.snd h
  dsimp only at hx he
  have ht : ¬IsCellTree (parity (freeEdge n i).1,(freeEdge n i).2):=freeEdge_not_tree n i
  change ψ (lowerSite (freeEdge n i).1)*freeProfile a (parity (freeEdge n i).1) (freeEdge n i).2=_
  rw [hx,freeProfile,dite_eq_right ht]
  exact congrArg (fun q : FreeCell=>ψ x*a q) he

/-- The exact inverse transform synthesizes all actual free variables, with no discarded mode. -/
theorem fourierInverse_eq_sum_mode (n : ℕ) (c : AddChar (Site 4 n) ℂ × FreeCell → ℂ) :
    (fourierEquiv n).symm c=∑ψ : AddChar (Site 4 n) ℂ,modeNoise ψ (fun e=>c (ψ,e)) := by
  funext i
  obtain ⟨⟨x,e⟩,rfl⟩:=(rootCellEquiv n).symm.surjective i
  rw [fourierInverse_apply]
  simp only [Fintype.sum_apply,modeNoise_rootCell]

open SU2WilsonAveragedGaussian
lemma extendFree_fourierInverse (n : ℕ) (c : AddChar (Site 4 n) ℂ × FreeCell → ℂ) :
    extendFree n ((fourierEquiv n).symm c)=
      ∑ψ : AddChar (Site 4 n) ℂ,amplitude ψ (freeProfile (fun e=>c (ψ,e))) := by
  rw [fourierInverse_eq_sum_mode]
  change extendL n (∑ψ : AddChar (Site 4 n) ℂ,modeNoise ψ (fun e=>c (ψ,e)))=_
  rw [map_sum]
  exact Finset.sum_congr rfl (fun ψ _=>extendFree_modeNoise ψ (fun e=>c (ψ,e)))

lemma curl_fourierInverse (n : ℕ) (ζ : Fin 4 → ℂ)
    (c : AddChar (Site 4 n) ℂ × FreeCell → ℂ) (x : Site 4 (doubleIndex n)) (p : Plane 4) :
    MaxwellAveragedBackground.curlAt ζ (extendFree n ((fourierEquiv n).symm c)) x p.1.1 p.1.2=
      ∑ψ : AddChar (Site 4 n) ℂ,ψ (lowerSite x)*
        cellCurl ψ ζ (freeProfile (fun e=>c (ψ,e))) (parity x) p.1.1 p.1.2 := by
  change curlL ζ (extendL n ((fourierEquiv n).symm c)) (x,p)=_
  rw [show extendL n ((fourierEquiv n).symm c)=
      ∑ψ : AddChar (Site 4 n) ℂ,amplitude ψ (freeProfile (fun e=>c (ψ,e))) from
    extendFree_fourierInverse n c,map_sum]
  simp only [Fintype.sum_apply,curlL_apply,curl_amplitude]

lemma block_fourierInverse (n : ℕ) (ζ : Fin 4 → ℂ)
    (c : AddChar (Site 4 n) ℂ × FreeCell → ℂ) (x : Site 4 n) (μ : Fin 4) :
    MaxwellAveragedBackground.block ζ (extendFree n ((fourierEquiv n).symm c)) (x,μ)=
      ∑ψ : AddChar (Site 4 n) ℂ,ψ x*cellBlock ψ ζ (freeProfile (fun e=>c (ψ,e))) μ := by
  change blockL ζ (extendL n ((fourierEquiv n).symm c)) (x,μ)=_
  rw [show extendL n ((fourierEquiv n).symm c)=
      ∑ψ : AddChar (Site 4 n) ℂ,amplitude ψ (freeProfile (fun e=>c (ψ,e))) from
    extendFree_fourierInverse n c,map_sum]
  simp only [Fintype.sum_apply,blockL_apply,block_amplitude]

/-- The full fine Maxwell energy is exactly the finite sum of its cell energies. -/
theorem energy_fourierInverse (n : ℕ) (ζ : Fin 4 → ℂ)
    (c : AddChar (Site 4 n) ℂ × FreeCell → ℂ) :
    MaxwellAveragedBackground.energy ζ (extendFree n ((fourierEquiv n).symm c))=
      Fintype.card (Site 4 n)*∑ψ : AddChar (Site 4 n) ℂ,
        cellEnergy ψ ζ (freeProfile (fun e=>c (ψ,e))) := by
  unfold MaxwellAveragedBackground.energy
  rw [Fintype.sum_prod_type,←Equiv.sum_comp (siteEquiv n)]
  simp only [siteEquiv,Equiv.coe_fn_mk,Fintype.sum_prod_type]
  simp_rw [curl_fourierInverse,embed_corner_lowerSite,embed_corner_parity]
  have h:=sum_norm_synthesis_vector (G:=Site 4 n)
    (fun ψ (r : Cell.Corner × Plane 4)=>cellCurl ψ ζ
      (freeProfile (fun e=>c (ψ,e))) r.1 r.2.1.1 r.2.1.2)
  simpa only [Fintype.sum_prod_type,cellEnergy] using h

theorem blockMass_fourierInverse (n : ℕ) (ζ : Fin 4 → ℂ)
    (c : AddChar (Site 4 n) ℂ × FreeCell → ℂ) :
    (∑l : Link 4 n,‖MaxwellAveragedBackground.block ζ (extendFree n ((fourierEquiv n).symm c)) l‖^2)=
      Fintype.card (Site 4 n)*∑ψ : AddChar (Site 4 n) ℂ,∑μ : Fin 4,
        ‖cellBlock ψ ζ (freeProfile (fun e=>c (ψ,e))) μ‖^2 := by
  rw [Fintype.sum_prod_type]
  simp_rw [block_fourierInverse]
  exact sum_norm_synthesis_vector _

/-- All counting-measure factors are retained in the actual quadratic Fourier decomposition. -/
theorem chargedTangentAction_fourierInverse (n : ℕ)
    (u : ℕ → Fin 4 → ℂ) (hu : ∀k μ,‖u k μ‖=1) (α : ℝ)
    (c : AddChar (Site 4 n) ℂ × FreeCell → ℂ) :
    chargedTangentAction n 0 α u ((fourierEquiv n).symm c)=
      Fintype.card (Site 4 n)*∑ψ : AddChar (Site 4 n) ℂ,
        cellAction ψ (fun μ=>(u 1 μ)^2) α (fun e=>c (ψ,e)) := by
  have hm:=chargedMismatch_eq_unanchored n 0 u hu ((fourierEquiv n).symm c)
  unfold chargedTangentAction
  change (1/2:ℝ)*(MaxwellAveragedBackground.energy (fun μ=>(u 1 μ)^2)
    (extendFree n ((fourierEquiv n).symm c))+α*chargedMismatch n 0 u ((fourierEquiv n).symm c))=_
  rw [hm]
  change (1/2:ℝ)*(MaxwellAveragedBackground.energy (fun μ=>(u 1 μ)^2)
    (extendFree n ((fourierEquiv n).symm c))+α*∑l : Link 4 n,‖0-
      MaxwellAveragedBackground.block (fun μ=>(u 1 μ)^2) (extendFree n ((fourierEquiv n).symm c)) l‖^2)=_
  simp only [zero_sub,norm_neg]
  rw [energy_fourierInverse,blockMass_fourierInverse]
  simp only [cellAction,mul_add]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum]
  ring

lemma mass_modeNoise {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (a : FreeCell → ℂ) :
    (∑i : RootIndex n,‖modeNoise ψ a i‖^2)=
      Fintype.card (Site 4 n)*∑e : FreeCell,‖a e‖^2 := by
  rw [←Equiv.sum_comp (rootCellEquiv n).symm]
  simp only [Fintype.sum_prod_type,modeNoise_rootCell,norm_mul,AddChar.norm_apply,one_mul,
    sum_const,card_univ,nsmul_eq_mul]

lemma modeNoise_injective {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) : Function.Injective (modeNoise ψ) := by
  intro a b h
  funext e
  have hi:=congrFun h ((rootCellEquiv n).symm (0,e))
  simpa only [modeNoise_rootCell,AddChar.map_zero_eq_one,one_mul] using hi

/-- The rate precedes volume, character and compatible flat background, with depth fixed to one step. -/
theorem cellAction_lower {α : ℝ} (hα : 0<α) (n : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (ψ : AddChar (Site 4 n) ℂ) (a : FreeCell → ℂ) :
    (2*SU2WilsonAveragedFixedRoot.fixedNoiseRate α 0/Real.pi^2)*(∑e : FreeCell,‖a e‖^2)≤
      cellAction ψ (fun μ=>(b 1 μ:ℂ)^2) α a := by
  have h:=chargedTangentAction_lower hα n 0 b hb (modeNoise ψ a)
  erw [mass_modeNoise ψ a,chargedTangentAction_mode ψ _ (fun k μ=>(b k μ).norm_coe)] at h
  have hN : 0<(Fintype.card (Site 4 n):ℝ):=Nat.cast_pos.mpr Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hN).mp
  calc
    _=(2*SU2WilsonAveragedFixedRoot.fixedNoiseRate α 0/Real.pi^2)*
        (Fintype.card (Site 4 n)*∑e : FreeCell,‖a e‖^2) := by ring
    _≤_ := h

def profileL (e : Cell.Corner × Fin 4) : (FreeCell → ℂ) →ₗ[ℂ] ℂ:=
  if h : IsCellTree e then 0 else LinearMap.proj ⟨e,h⟩

lemma profileL_apply (a : FreeCell → ℂ) (ε : Cell.Corner) (μ : Fin 4) :
    profileL (ε,μ) a=freeProfile a ε μ := by
  unfold profileL freeProfile
  split_ifs <;> rfl

def cellCurlL {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) :
    (FreeCell → ℂ) →ₗ[ℂ] (Cell.Corner × Plane 4 → ℂ):=
  LinearMap.pi (fun r=>profileL (r.1,r.2.1.1)+
    (ζ r.2.1.1*wrap ψ r.1 r.2.1.1) • profileL (flip r.1 r.2.1.1,r.2.1.2)-
    (ζ r.2.1.2*wrap ψ r.1 r.2.1.2) • profileL (flip r.1 r.2.1.2,r.2.1.1)-
    profileL (r.1,r.2.1.2))

lemma cellCurlL_apply {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (a : FreeCell → ℂ) (ε : Cell.Corner) (p : Plane 4) :
    cellCurlL ψ ζ a (ε,p)=cellCurl ψ ζ (freeProfile a) ε p.1.1 p.1.2 := by
  simp only [cellCurlL,LinearMap.pi_apply,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,profileL_apply,smul_eq_mul,cellCurl]

def cellBlockL {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) :
    (FreeCell → ℂ) →ₗ[ℂ] (Fin 4 → ℂ):=
  LinearMap.pi (fun μ=>(1/16:ℂ) • ∑ε : Cell.Corner,MaxwellAveragedBackground.cellPhase ζ ε •
    (profileL (ε,μ)+(ζ μ*wrap ψ ε μ) • profileL (flip ε μ,μ)))

lemma cellBlockL_apply {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (a : FreeCell → ℂ) (μ : Fin 4) :
    cellBlockL ψ ζ a μ=cellBlock ψ ζ (freeProfile a) μ := by
  simp only [cellBlockL,LinearMap.pi_apply,LinearMap.smul_apply,LinearMap.sum_apply,
    LinearMap.add_apply,profileL_apply,smul_eq_mul,cellBlock]

abbrev CellRow:=(Cell.Corner × Plane 4) ⊕ Fin 4

def cellRowL {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) (α : ℝ) :
    (FreeCell → ℂ) →ₗ[ℂ] (CellRow → ℂ):=
  LinearMap.pi (fun r=>match r with
  | .inl p=>(LinearMap.proj p).comp (cellCurlL ψ ζ)
  | .inr μ=>(Real.sqrt α:ℂ) • (LinearMap.proj μ).comp (cellBlockL ψ ζ))

lemma cellAction_eq_rowNorm {α : ℝ} (hα : 0≤α) {n : ℕ} (ψ : AddChar (Site 4 n) ℂ)
    (ζ : Fin 4 → ℂ) (a : FreeCell → ℂ) :
    cellAction ψ ζ α a=(1/2:ℝ)*∑r : CellRow,‖cellRowL ψ ζ α a r‖^2 := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  change _=(1/2:ℝ)*((∑ε : Cell.Corner,∑p : Plane 4,‖cellCurlL ψ ζ a (ε,p)‖^2)+
    ∑μ : Fin 4,‖(Real.sqrt α:ℂ)*cellBlockL ψ ζ a μ‖^2)
  simp_rw [cellCurlL_apply,cellBlockL_apply,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg α),Real.sq_sqrt hα]
  rw [←Finset.mul_sum]
  rfl

def cellRowMatrix {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) (α : ℝ) :
    Matrix CellRow FreeCell ℂ:=LinearMap.toMatrix' (cellRowL ψ ζ α)

def cellGram {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) (α : ℝ) : Matrix FreeCell FreeCell ℂ:=
  (cellRowMatrix ψ ζ α).conjTranspose*cellRowMatrix ψ ζ α

lemma cellRowMatrix_mulVec {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) (α : ℝ)
    (a : FreeCell → ℂ) : cellRowMatrix ψ ζ α *ᵥ a=cellRowL ψ ζ α a :=
  LinearMap.toMatrix'_mulVec _ _

lemma cellGram_quadratic {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) (α : ℝ)
    (a : FreeCell → ℂ) :
    star a ⬝ᵥ (cellGram ψ ζ α *ᵥ a)=((∑r : CellRow,‖cellRowL ψ ζ α a r‖^2 : ℝ):ℂ) := by
  simpa only [cellGram,cellRowMatrix_mulVec] using
    Mettapedia.ProbabilityTheory.GaussianMatrixIntegral.gram_quadratic (cellRowMatrix ψ ζ α) a

lemma cellAction_eq_gram {α : ℝ} (hα : 0≤α) {n : ℕ} (ψ : AddChar (Site 4 n) ℂ)
    (ζ : Fin 4 → ℂ) (a : FreeCell → ℂ) :
    cellAction ψ ζ α a=(1/2:ℝ)*(star a ⬝ᵥ (cellGram ψ ζ α *ᵥ a)).re := by
  rw [cellGram_quadratic,Complex.ofReal_re,cellAction_eq_rowNorm hα]

lemma cellRowL_eq_zero_iff {α : ℝ} (hα : 0<α) (n : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (ψ : AddChar (Site 4 n) ℂ) (a : FreeCell → ℂ) :
    cellRowL ψ (fun μ=>(b 1 μ:ℂ)^2) α a=0 ↔ a=0 := by
  constructor
  · intro ha
    have hlo:=cellAction_lower hα n b hb ψ a
    have h0 : cellAction ψ (fun μ=>(b 1 μ:ℂ)^2) α a=0 := by
      rw [cellAction_eq_rowNorm hα.le,ha]
      simp
    rw [h0] at hlo
    have hc : 0<2*SU2WilsonAveragedFixedRoot.fixedNoiseRate α 0/Real.pi^2:=by
      have hf:=SU2WilsonAveragedFixedRoot.fixedNoiseRate_pos hα 0
      positivity
    have hm : (∑e : FreeCell,‖a e‖^2)≤0 := by
      by_contra hn
      exact (not_lt_of_ge hlo) (mul_pos hc (lt_of_not_ge hn))
    funext e
    have hi : ‖a e‖^2≤∑r : FreeCell,‖a r‖^2:=
      Finset.single_le_sum (fun r _=>sq_nonneg ‖a r‖) (Finset.mem_univ e)
    have hn : ‖a e‖=0:=by nlinarith only [hi,hm,norm_nonneg (a e)]
    exact norm_eq_zero.mp hn
  · rintro rfl
    exact map_zero _

theorem cellGram_posDef {α : ℝ} (hα : 0<α) (n : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (ψ : AddChar (Site 4 n) ℂ) :
    (cellGram ψ (fun μ=>(b 1 μ:ℂ)^2) α).PosDef := by
  unfold cellGram
  apply Matrix.PosDef.conjTranspose_mul_self
  intro a c hac
  simp only [cellRowMatrix_mulVec] at hac
  have hz : cellRowL ψ (fun μ=>(b 1 μ:ℂ)^2) α (a-c)=0 := by rw [map_sub,hac,sub_self]
  exact sub_eq_zero.mp ((cellRowL_eq_zero_iff hα n b hb ψ (a-c)).mp hz)

private lemma det_re_pos_of_posDef {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (h : M.PosDef) : 0 < M.det.re :=
  (Complex.pos_iff.mp h.det_pos).1

set_option backward.isDefEq.respectTransparency true in
attribute [local irreducible] Matrix.det in
lemma cellGram_det_re_pos {α : ℝ} (hα : 0<α) (n : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (ψ : AddChar (Site 4 n) ℂ) :
    0<(cellGram ψ (fun μ=>(b 1 μ:ℂ)^2) α).det.re :=
  det_re_pos_of_posDef (cellGram_posDef hα n b hb ψ)

/-- Synthesis acts on all momentum profiles; its volume factor is common to backgrounds. -/
def synthesisEquiv (n : ℕ) :
    (AddChar (Site 4 n) ℂ → FreeCell → ℂ) ≃ₗ[ℂ] (RootIndex n → ℂ):=
  ((LinearEquiv.curry ℂ ℂ (AddChar (Site 4 n) ℂ) FreeCell).symm).trans (fourierEquiv n).symm

lemma chargedTangentAction_synthesis (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hu : ∀k μ,‖u k μ‖=1)
    (α : ℝ) (c : AddChar (Site 4 n) ℂ → FreeCell → ℂ) :
    chargedTangentAction n 0 α u (synthesisEquiv n c)=
      Fintype.card (Site 4 n)*∑ψ : AddChar (Site 4 n) ℂ,
        cellAction ψ (fun μ=>(u 1 μ)^2) α (c ψ) :=
  chargedTangentAction_fourierInverse n u hu α (fun r=>c r.1 r.2)

theorem integral_charged_synthesis (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hu : ∀k μ,‖u k μ‖=1) (α : ℝ) :
    (∫c : (AddChar (Site 4 n) ℂ → FreeCell → ℂ),
      Real.exp (-chargedTangentAction n 0 α u (synthesisEquiv n c)))=
    ∏ψ : AddChar (Site 4 n) ℂ,∫a : (FreeCell → ℂ),
      Real.exp (-(Fintype.card (Site 4 n):ℝ)*cellAction ψ (fun μ=>(u 1 μ)^2) α a) := by
  have he (c : AddChar (Site 4 n) ℂ → FreeCell → ℂ) :
      Real.exp (-chargedTangentAction n 0 α u (synthesisEquiv n c))=
        ∏ψ : AddChar (Site 4 n) ℂ,Real.exp (-(Fintype.card (Site 4 n):ℝ)*
          cellAction ψ (fun μ=>(u 1 μ)^2) α (c ψ)) := by
    rw [chargedTangentAction_synthesis n u hu,←neg_mul,Finset.mul_sum,Real.exp_sum]
  simp_rw [he]
  exact integral_fintype_prod_volume_eq_prod
    (fun (ψ : AddChar (Site 4 n) ℂ) (a : FreeCell → ℂ)=>
      Real.exp (-(Fintype.card (Site 4 n):ℝ)*cellAction ψ (fun μ=>(u 1 μ)^2) α a))

lemma measurable_charged_density {α : ℝ} (hα : 0≤α) (n : ℕ)
    (u : ℕ → Fin 4 → ℂ) (hu : ∀k μ,‖u k μ‖=1) :
    Measurable (fun a : RootIndex n → ℂ=>Real.exp (-chargedTangentAction n 0 α u a)) := by
  have he : (fun a : RootIndex n → ℂ=>Real.exp (-chargedTangentAction n 0 α u a))=
      Mettapedia.ProbabilityTheory.GaussianMatrixIntegral.density (gramMatrix n 0 α u) := by
    funext a
    rw [chargedTangentAction_eq_gram hα n 0 u hu a]
    unfold Mettapedia.ProbabilityTheory.GaussianMatrixIntegral.density
    congr 1
    ring
  rw [he]
  apply Continuous.measurable
  unfold Mettapedia.ProbabilityTheory.GaussianMatrixIntegral.density Matrix.mulVec dotProduct
  fun_prop

/-- The same exact Fourier Jacobian cancels, with none supplied as a hypothesis. -/
theorem chargedPartition_ratio_fourier {α : ℝ} (hα : 0≤α) (n : ℕ)
    (u v : ℕ → Fin 4 → ℂ) (hu : ∀k μ,‖u k μ‖=1) (hv : ∀k μ,‖v k μ‖=1) :
    chargedPartition n 0 α u/chargedPartition n 0 α v=
      (∏ψ : AddChar (Site 4 n) ℂ,∫a : (FreeCell → ℂ),
        Real.exp (-(Fintype.card (Site 4 n):ℝ)*cellAction ψ (fun μ=>(u 1 μ)^2) α a))/
      (∏ψ : AddChar (Site 4 n) ℂ,∫a : (FreeCell → ℂ),
        Real.exp (-(Fintype.card (Site 4 n):ℝ)*cellAction ψ (fun μ=>(v 1 μ)^2) α a)) := by
  have he:=Mettapedia.ProbabilityTheory.GaussianMatrixIntegral.integral_ratio_linearEquiv
    ((synthesisEquiv n).restrictScalars ℝ) volume volume
    (fun a : RootIndex n → ℂ=>Real.exp (-chargedTangentAction n 0 α u a))
    (fun a : RootIndex n → ℂ=>Real.exp (-chargedTangentAction n 0 α v a))
    (measurable_charged_density hα n u hu) (measurable_charged_density hα n v hv)
  change (∫c : (AddChar (Site 4 n) ℂ → FreeCell → ℂ),
      Real.exp (-chargedTangentAction n 0 α u (synthesisEquiv n c)))/
    (∫c : (AddChar (Site 4 n) ℂ → FreeCell → ℂ),
      Real.exp (-chargedTangentAction n 0 α v (synthesisEquiv n c)))=
    chargedPartition n 0 α u/chargedPartition n 0 α v at he
  rw [integral_charged_synthesis n u hu α,integral_charged_synthesis n v hv α] at he
  exact he.symm

lemma cellIntegral_eq_matrix {α : ℝ} (hα : 0≤α) {n : ℕ} (ψ : AddChar (Site 4 n) ℂ)
    (ζ : Fin 4 → ℂ) (r : ℝ) :
    (∫a : (FreeCell → ℂ),Real.exp (-r*cellAction ψ ζ α a))=
      Mettapedia.ProbabilityTheory.GaussianMatrixIntegral.partition (r • cellGram ψ ζ α) := by
  unfold Mettapedia.ProbabilityTheory.GaussianMatrixIntegral.partition
  apply integral_congr_ae
  filter_upwards [] with a
  rw [cellAction_eq_gram hα,Mettapedia.ProbabilityTheory.GaussianMatrixIntegral.density,
    Matrix.smul_mulVec,dotProduct_smul,Complex.smul_re,smul_eq_mul]
  refine congrArg Real.exp ?_
  ring

/-- The actual one-step Haar tangent ratio is the complete finite product of 49-dimensional determinants. -/
theorem chargedPartition_ratio_cellDet {α : ℝ} (hα : 0<α) (n : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    chargedPartition n 0 α (fun k μ=>(b k μ:ℂ))/chargedPartition n 0 α (fun _ _=>1)=
      ∏ψ : AddChar (Site 4 n) ℂ,
        (cellGram ψ (fun _=>1) α).det.re/(cellGram ψ (fun μ=>(b 1 μ:ℂ)^2) α).det.re := by
  have hf:=chargedPartition_ratio_fourier hα.le n (fun k μ=>(b k μ:ℂ))
    (fun _ _=>1) (fun k μ=>(b k μ).norm_coe) (fun _ _=>norm_one)
  rw [hf]
  simp only [one_pow]
  rw [←Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro ψ _
  rw [cellIntegral_eq_matrix hα.le,cellIntegral_eq_matrix hα.le]
  have hN : 0<(Fintype.card (Site 4 n):ℝ):=Nat.cast_pos.mpr Fintype.card_pos
  exact Mettapedia.ProbabilityTheory.GaussianMatrixIntegral.partition_smul_ratio
    (cellGram ψ (fun μ=>(b 1 μ:ℂ)^2) α) (cellGram ψ (fun _=>1) α)
    (cellGram_posDef hα n b hb ψ)
    (by simpa only [Circle.coe_one,one_pow] using
      cellGram_posDef hα n (fun _ _=>1) (by intros;simp) ψ) hN

theorem historyTangentPartition_ratio_cellDet {α : ℝ} (hα : 0<α) (n : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    SU2WilsonAveragedHaarHistory.historyTangentPartition n 0 α (circleFamily n b 0)/
      SU2WilsonAveragedHaarHistory.historyTangentPartition n 0 α 1=
      ∏ψ : AddChar (Site 4 n) ℂ,
        (cellGram ψ (fun _=>1) α).det.re/(cellGram ψ (fun μ=>(b 1 μ:ℂ)^2) α).det.re := by
  rw [historyTangentPartition_ratio_charged hα n 0 b hb,chargedPartition_ratio_cellDet hα n b hb]

theorem tendsto_generatedFreeEnergy_cellDet {α : ℝ} (hα : 0<α) (n : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    Tendsto (fun t : ℝ=>SU2WilsonAveragedLaplace.generatedFreeEnergy n 0 ((t^2)⁻¹) α (circleFamily n b 0))
      (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 (-Real.log (∏ψ : AddChar (Site 4 n) ℂ,
        (cellGram ψ (fun _=>1) α).det.re/(cellGram ψ (fun μ=>(b 1 μ:ℂ)^2) α).det.re))) := by
  rw [←chargedPartition_ratio_cellDet hα n b hb]
  exact tendsto_generatedFreeEnergy_charged hα n 0 b hb

/-- The usual finite-torus momenta, as actual multiplicative characters. -/
def momentumChar (n : ℕ) (p : Site 4 n) : AddChar (Site 4 n) ℂ where
  toFun x:=∏μ : Fin 4,(AddChar.zmod (n+3) (p μ) (x μ):ℂ)
  map_zero_eq_one':=by simp only [Pi.zero_apply,AddChar.map_zero_eq_one,Circle.coe_one,Finset.prod_const_one]
  map_add_eq_mul' x y:=by
    simp only [Pi.add_apply,AddChar.map_add_eq_mul,Circle.coe_mul,Finset.prod_mul_distrib]

lemma momentumChar_single (n : ℕ) (p : Site 4 n) (μ : Fin 4) (t : ZMod (n+3)) :
    momentumChar n p (Pi.single μ t)=(AddChar.zmod (n+3) (p μ) t:ℂ) := by
  simp [momentumChar,Pi.single_apply,apply_ite]

lemma momentumChar_injective (n : ℕ) : Function.Injective (momentumChar n) := by
  intro p q h
  funext μ
  apply AddChar.zmod_injective
  apply DFunLike.ext
  intro t
  apply Subtype.ext
  have ht:=DFunLike.congr_fun h (Pi.single μ t)
  simpa only [momentumChar_single] using ht

/-- Every actual finite character occurs exactly once in the momentum enumeration. -/
def momentumEquiv (n : ℕ) : Site 4 n ≃ AddChar (Site 4 n) ℂ:=
  Equiv.ofBijective (momentumChar n) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨momentumChar_injective n,(AddChar.card_eq (α:=Site 4 n)).symm⟩)

lemma momentumChar_step (n : ℕ) (p : Site 4 n) (μ : Fin 4) :
    momentumChar n p (step μ)=(AddChar.zmod (n+3) (p μ) 1:ℂ) := by
  have he : (step μ : Site 4 n)=Pi.single μ 1 := by
    funext ν
    simp only [step,Pi.single_apply]
  rw [he,momentumChar_single]

/-- The exact determinant product may equivalently be indexed by all torus momenta. -/
theorem chargedPartition_ratio_momentumDet {α : ℝ} (hα : 0<α) (n : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    chargedPartition n 0 α (fun k μ=>(b k μ:ℂ))/chargedPartition n 0 α (fun _ _=>1)=
      ∏p : Site 4 n,
        (cellGram (momentumChar n p) (fun _=>1) α).det.re/
          (cellGram (momentumChar n p) (fun μ=>(b 1 μ:ℂ)^2) α).det.re := by
  rw [chargedPartition_ratio_cellDet hα n b hb]
  exact (Equiv.prod_comp (momentumEquiv n) _).symm

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedFourier
