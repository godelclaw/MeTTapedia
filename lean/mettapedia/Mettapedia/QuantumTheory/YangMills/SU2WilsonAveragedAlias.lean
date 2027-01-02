import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedFourier
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSchur

/-!
# Complete Fourier recursion for the actual averaged Wilson Haar tangent

The generated link action is a finite Fourier multiplier. Restricting it
to the actual 49 free cell directions gives the exact sixteen-alias matrix,
including its factor `1/16`. Every coarse character has exactly sixteen
fine extensions; the aliases `p + L * epsilon` enumerate them without
omission, and their half-momentum and corner phases are computed explicitly.

The actual soft block and its adjoint transport each mode. Conditional
positivity passes to the cell matrices and their inverses. Elimination
gives the four-component Schur symbol. Conjugacy through the complete
Fourier basis retains every conditional determinant. Starting from the
physical Maxwell form, this proves the full finite-depth determinant
product of the actual Wilson Haar tangent and its nonlinear Haar limit.
The first conditional cell is exactly the existing one-step cell Gram.

The side-three, two-step flat toron is instantiated without a numerical
hypothesis. A negative determinant correction would imply actual negative
free energies at arbitrarily large beta. Numerical inequalities are kept
as explicit premises; no determinant sign or relative finite-beta error
uniform in volume is proved here. Volume and depth precede the Haar limit.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical ComplexOrder Matrix Topology
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedAlias
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonAveragedFourier SU2WilsonAveragedSchur
open SU2WilsonAveragedCartanJets SU2WilsonAveragedRooted
open SU2WilsonAveragedHaarFrames WilsonBlockGauge SU2WilsonAveragedGaussian
open Mettapedia.ProbabilityTheory.GaussianSchurComplement

/-! ## Coarse and fine characters -/

def doublingHom (n : ℕ) : Site 4 n →+ Site 4 (doubleIndex n) where
  toFun:=doubleSite
  map_zero':=by funext μ;exact map_zero _
  map_add':=doubleSite_add

def restrictChar {n : ℕ} (χ : AddChar (Site 4 (doubleIndex n)) ℂ) : AddChar (Site 4 n) ℂ:=
  χ.compAddMonoidHom (doublingHom n)

def offset (n : ℕ) (ε : Cell.Corner) : Site 4 (doubleIndex n):=fun μ=>(ε μ).val

lemma cellPoint_double_offset (n : ℕ) (x : Site 4 n) (ε : Cell.Corner) :
    MaxwellAveragedBlock.cellPoint x ε=doubleSite x+offset n ε := rfl

lemma char_cellPoint {n : ℕ} (χ : AddChar (Site 4 (doubleIndex n)) ℂ)
    (x : Site 4 n) (ε : Cell.Corner) :
    χ (MaxwellAveragedBlock.cellPoint x ε)=restrictChar χ x*χ (offset n ε) := by
  rw [cellPoint_double_offset,AddChar.map_add_eq_mul]
  rfl

lemma fine_mode_coefficient {n : ℕ} (χ : AddChar (Site 4 (doubleIndex n)) ℂ)
    (ψ : AddChar (Site 4 n) ℂ) (a : Cell.Corner → Fin 4 → ℂ) (ν : Fin 4) :
    (∑y : Site 4 (doubleIndex n),star (χ y)*amplitude ψ a (y,ν))=
      if restrictChar χ=ψ then (Fintype.card (Site 4 n):ℂ)*
        ∑ε : Cell.Corner,star (χ (offset n ε))*a ε ν else 0 := by
  rw [←Equiv.sum_comp (WilsonMaxwellBlock.siteEquiv n)]
  simp only [WilsonMaxwellBlock.siteEquiv,Equiv.coe_fn_mk,Fintype.sum_prod_type]
  have hc (x : Site 4 n) (ε : Cell.Corner) :
      embed x (Cell.corner ε)=MaxwellAveragedBlock.cellPoint x ε:=
    (cellPoint_eq_embed x ε).symm
  simp_rw [hc,char_cellPoint,amplitude_cellPoint,star_mul]
  calc
    _=(∑x : Site 4 n,star (restrictChar χ x)*ψ x)*
        (∑ε : Cell.Corner,star (χ (offset n ε))*a ε ν) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ε _
      ring
    _=_ := by rw [sum_star_char];split_ifs <;> simp only [zero_mul]

/-! ## Full physical Fourier multipliers -/

def multiplier (n : ℕ) (K : AddChar (Site 4 n) ℂ → Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Link 4 n) (Link 4 n) ℂ:=fun e f=>
  (Fintype.card (Site 4 n):ℂ)⁻¹*∑χ : AddChar (Site 4 n) ℂ,
    χ e.1*star (χ f.1)*K χ e.2 f.2

lemma multiplier_mulVec (n : ℕ) (K : AddChar (Site 4 n) ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (A : Link 4 n → ℂ) (x : Site 4 n) (μ : Fin 4) :
    (multiplier n K *ᵥ A) (x,μ)=(Fintype.card (Site 4 n):ℂ)⁻¹*
      ∑χ : AddChar (Site 4 n) ℂ,χ x*∑ν : Fin 4,K χ μ ν*∑y : Site 4 n,star (χ y)*A (y,ν) := by
  change (∑e : Link 4 n,multiplier n K (x,μ) e*A e)=_
  calc
    _=(Fintype.card (Site 4 n):ℂ)⁻¹*∑χ : AddChar (Site 4 n) ℂ,
        χ x*∑e : Link 4 n,star (χ e.1)*K χ μ e.2*A e := by
      simp only [multiplier,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro χ _
      apply Finset.sum_congr rfl
      intro e _
      ring
    _=_ := by
      congr 1
      apply Finset.sum_congr rfl
      intro χ _
      congr 1
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ν _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring

lemma card_fine_sites (n : ℕ) :
    Fintype.card (Site 4 (doubleIndex n))=Fintype.card (Site 4 n)*16 := by
  have h: Fintype.card Cell.Corner=16:=by decide
  have he:=Fintype.card_congr (WilsonMaxwellBlock.siteEquiv n)
  rw [Fintype.card_prod,h] at he
  exact he.symm

lemma fine_card_ratio (n : ℕ) :
    (Fintype.card (Site 4 (doubleIndex n)):ℂ)⁻¹*(Fintype.card (Site 4 n):ℂ)=(1/16:ℂ) := by
  rw [card_fine_sites,Nat.cast_mul]
  have hn : (Fintype.card (Site 4 n):ℂ)≠0:=Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp
  norm_num

lemma fine_mode_term {n : ℕ} (χ : AddChar (Site 4 (doubleIndex n)) ℂ)
    (ψ : AddChar (Site 4 n) ℂ) (a : Cell.Corner → Fin 4 → ℂ)
    (K : Matrix (Fin 4) (Fin 4) ℂ) (x : Site 4 n) (ε : Cell.Corner) (μ : Fin 4) :
    χ (MaxwellAveragedBlock.cellPoint x ε)*∑ν : Fin 4,K μ ν*
      (if restrictChar χ=ψ then (Fintype.card (Site 4 n):ℂ)*
        ∑δ : Cell.Corner,star (χ (offset n δ))*a δ ν else 0)=
      (Fintype.card (Site 4 n):ℂ)*ψ x*
        (if restrictChar χ=ψ then χ (offset n ε)*∑ν : Fin 4,K μ ν*
          ∑δ : Cell.Corner,star (χ (offset n δ))*a δ ν else 0) := by
  by_cases h : restrictChar χ=ψ
  · simp only [h,ite_true,char_cellPoint]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ν _
    apply Finset.sum_congr rfl
    intro δ _
    ring
  · simp only [h,ite_false,mul_zero,Finset.sum_const_zero]

/-- Exact fine Fourier restriction to a coarse parity mode. -/
theorem multiplier_amplitude {n : ℕ}
    (K : AddChar (Site 4 (doubleIndex n)) ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (ψ : AddChar (Site 4 n) ℂ) (a : Cell.Corner → Fin 4 → ℂ)
    (x : Site 4 n) (ε : Cell.Corner) (μ : Fin 4) :
    (multiplier (doubleIndex n) K *ᵥ amplitude ψ a) (MaxwellAveragedBlock.cellPoint x ε,μ)=
      ψ x*(1/16:ℂ)*∑χ : AddChar (Site 4 (doubleIndex n)) ℂ,
        if restrictChar χ=ψ then χ (offset n ε)*∑ν : Fin 4,K χ μ ν*
          ∑δ : Cell.Corner,star (χ (offset n δ))*a δ ν else 0 := by
  rw [multiplier_mulVec]
  simp_rw [fine_mode_coefficient,fine_mode_term]
  rw [←Finset.mul_sum]
  calc
    _=((Fintype.card (Site 4 (doubleIndex n)):ℂ)⁻¹*(Fintype.card (Site 4 n):ℂ))*ψ x*
        ∑χ : AddChar (Site 4 (doubleIndex n)) ℂ,
          if restrictChar χ=ψ then χ (offset n ε)*∑ν : Fin 4,K χ μ ν*
            ∑δ : Cell.Corner,star (χ (offset n δ))*a δ ν else 0 := by ring
    _=_ := by rw [fine_card_ratio];ring

/-! ## The actual free cell coordinates -/

lemma sum_freeProfile (a : FreeCell → ℂ) (g : Cell.Corner × Fin 4 → ℂ) :
    (∑δ : Cell.Corner,∑ν : Fin 4,g (δ,ν)*freeProfile a δ ν)=
      ∑e : FreeCell,g e.val*a e := by
  rw [←Fintype.sum_prod_type (f:=fun e : Cell.Corner × Fin 4=>g e*freeProfile a e.1 e.2),
    ←Fintype.sum_subtype_add_sum_subtype IsCellTree]
  have hz : (∑e : {e : Cell.Corner × Fin 4 // IsCellTree e},
      g e.val*freeProfile a e.val.1 e.val.2)=0 := by
    apply Finset.sum_eq_zero
    intro e _
    rw [freeProfile_tree a e.val.1 e.val.2 e.property,mul_zero]
  rw [hz,zero_add]
  apply Finset.sum_congr rfl
  intro e _
  simp only [freeProfile,dite_eq_right e.property]

def aliasMatrix {n : ℕ} (ψ : AddChar (Site 4 n) ℂ)
    (K : AddChar (Site 4 (doubleIndex n)) ℂ → Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix FreeCell FreeCell ℂ:=fun e f=>
  (1/16:ℂ)*∑χ : AddChar (Site 4 (doubleIndex n)) ℂ,
    if restrictChar χ=ψ then χ (offset n e.val.1)*star (χ (offset n f.val.1))*K χ e.val.2 f.val.2 else 0

lemma aliasMatrix_mulVec {n : ℕ} (ψ : AddChar (Site 4 n) ℂ)
    (K : AddChar (Site 4 (doubleIndex n)) ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (a : FreeCell → ℂ) (e : FreeCell) :
    (aliasMatrix ψ K *ᵥ a) e=(1/16:ℂ)*∑χ : AddChar (Site 4 (doubleIndex n)) ℂ,
      if restrictChar χ=ψ then χ (offset n e.val.1)*∑ν : Fin 4,K χ e.val.2 ν*
        ∑δ : Cell.Corner,star (χ (offset n δ))*freeProfile a δ ν else 0 := by
  change (∑f : FreeCell,aliasMatrix ψ K e f*a f)=_
  simp only [aliasMatrix,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro χ _
  by_cases h : restrictChar χ=ψ
  · simp only [h,ite_true]
    have hs:=sum_freeProfile a (fun f=>star (χ (offset n f.1))*K χ e.val.2 f.2)
    calc
      _=(1/16:ℂ)*χ (offset n e.val.1)*
          (∑f : FreeCell,(star (χ (offset n f.val.1))*K χ e.val.2 f.val.2)*a f) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro f _
        ring
      _=_ := by
        rw [←hs]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro ν _
        apply Finset.sum_congr rfl
        intro δ _
        ring
  · simp only [h,ite_false,zero_mul,Finset.sum_const_zero,mul_zero]

lemma sum_over_free (n : ℕ) (g : Link 4 (doubleIndex n) → ℂ)
    (hg : ∀e,IsTree e → g e=0) :
    (∑e : Link 4 (doubleIndex n),g e)=∑i : RootIndex n,g (freeEdge n i) := by
  rw [←Fintype.sum_subtype_add_sum_subtype (IsTree (n:=n))]
  have hz : (∑e : {e : Link 4 (doubleIndex n) // IsTree e},g e.val)=0 := by
    apply Finset.sum_eq_zero
    intro e _
    exact hg e.val e.property
  rw [hz,zero_add]
  exact (Equiv.sum_comp (rootFreeEquiv n) (fun e : {e : Link 4 (doubleIndex n) // ¬IsTree e}=>g e.val)).symm

lemma extendFree_freeEdge {W : Type*} [Zero W] (n : ℕ) (a : RootIndex n → W) (i : RootIndex n) :
    extendFree n a (freeEdge n i)=a i := by
  rw [freeEdge_eq_tag,extendFree_index]
  cases i with
  | inl l=>rfl
  | inr i=>simp only [rootTag,dite_eq_right i.property]

lemma extendMatrix_adjoint (n : ℕ) (A : Link 4 (doubleIndex n) → ℂ) (i : RootIndex n) :
    ((extendMatrix n).conjTranspose *ᵥ A) i=A (freeEdge n i) := by
  change (∑e : Link 4 (doubleIndex n),star (extendMatrix n e i)*A e)=_
  have he (e : Link 4 (doubleIndex n)) : extendMatrix n e i=extendFree n (Pi.single i (1:ℂ)) e := rfl
  simp_rw [he]
  rw [sum_over_free n]
  · simp_rw [extendFree_freeEdge]
    simp only [Pi.single_apply,apply_ite,star_one,star_zero,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  · intro e ht
    rw [extendFree_tree n _ e ht,star_zero,zero_mul]

lemma freeEdge_rootCell (n : ℕ) (x : Site 4 n) (e : FreeCell) :
    freeEdge n ((rootCellEquiv n).symm (x,e))=(MaxwellAveragedBlock.cellPoint x e.val.1,e.val.2) := by
  have h:=congrArg Subtype.val ((rootFreeEquiv n).apply_symm_apply ((freeCellEquiv n).symm (x,e)))
  change freeEdge n ((rootCellEquiv n).symm (x,e))=_ at h
  simpa only [freeCellEquiv,Equiv.coe_fn_symm_mk,cellPoint_eq_embed] using h

/-- The physical generated action restricted to the actual 49 free cell directions. -/
def rootRestriction (n : ℕ)
    (K : AddChar (Site 4 (doubleIndex n)) ℂ → Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (RootIndex n) (RootIndex n) ℂ:=
  (extendMatrix n).conjTranspose*multiplier (doubleIndex n) K*extendMatrix n

/-- The 16-alias symbol is the exact action of this genuine physical matrix on every coarse mode. -/
theorem rootRestriction_mode (n : ℕ)
    (K : AddChar (Site 4 (doubleIndex n)) ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (ψ : AddChar (Site 4 n) ℂ) (a : FreeCell → ℂ) :
    rootRestriction n K *ᵥ modeNoise ψ a=modeNoise ψ (aliasMatrix ψ K *ᵥ a) := by
  unfold rootRestriction
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
  have hE : extendMatrix n *ᵥ modeNoise ψ a=amplitude ψ (freeProfile a) := by
    rw [show extendMatrix n *ᵥ modeNoise ψ a=extendFree n (modeNoise ψ a) from
      LinearMap.toMatrix'_mulVec (extendL n) (modeNoise ψ a),extendFree_modeNoise]
  rw [hE]
  funext i
  obtain ⟨⟨x,e⟩,rfl⟩:=(rootCellEquiv n).symm.surjective i
  rw [extendMatrix_adjoint,freeEdge_rootCell,multiplier_amplitude,modeNoise_rootCell,aliasMatrix_mulVec]
  ring

/-! ## Mode transport and conditional elimination -/

def linkMode {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (a : Fin 4 → ℂ) : Link 4 n → ℂ:=
  fun e=>ψ e.1*a e.2

lemma sum_mode_inner {G ρ : Type*} [AddCommGroup G] [Fintype G] [Fintype ρ]
    (ψ χ : AddChar G ℂ) (a b : ρ → ℂ) :
    (∑x : G,∑e : ρ,star (ψ x*a e)*(χ x*b e))=
      (if ψ=χ then (Fintype.card G:ℂ) else 0)*(star a ⬝ᵥ b) := by
  calc
    _=(∑x : G,star (ψ x)*χ x)*(∑e : ρ,star (a e)*b e) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [star_mul]
      ring
    _=_ := by rw [sum_star_char];rfl

lemma rootMode_inner {n : ℕ} (ψ χ : AddChar (Site 4 n) ℂ) (a b : FreeCell → ℂ) :
    star (modeNoise ψ a) ⬝ᵥ modeNoise χ b=
      (if ψ=χ then (Fintype.card (Site 4 n):ℂ) else 0)*(star a ⬝ᵥ b) := by
  change (∑i : RootIndex n,star (modeNoise ψ a i)*modeNoise χ b i)=_
  rw [←Equiv.sum_comp (rootCellEquiv n).symm,Fintype.sum_prod_type]
  simp only [modeNoise_rootCell]
  exact sum_mode_inner ψ χ a b

lemma linkMode_inner {n : ℕ} (ψ χ : AddChar (Site 4 n) ℂ) (a b : Fin 4 → ℂ) :
    star (linkMode ψ a) ⬝ᵥ linkMode χ b=
      (if ψ=χ then (Fintype.card (Site 4 n):ℂ) else 0)*(star a ⬝ᵥ b) := by
  change (∑e : Link 4 n,star (linkMode ψ a e)*linkMode χ b e)=_
  rw [Fintype.sum_prod_type]
  exact sum_mode_inner ψ χ a b

lemma eq_of_rootMode_inner (n : ℕ) (w z : RootIndex n → ℂ)
    (h : ∀ψ : AddChar (Site 4 n) ℂ,∀a : FreeCell → ℂ,
      star (modeNoise ψ a) ⬝ᵥ w=star (modeNoise ψ a) ⬝ᵥ z) : w=z := by
  have hv : ∀ψ : AddChar (Site 4 n) ℂ,∀a : FreeCell → ℂ,
      star (modeNoise ψ a) ⬝ᵥ (w-z)=0 := by
    intro ψ a
    rw [dotProduct_sub,h ψ a,sub_self]
  have he:=fourierInverse_eq_sum_mode n (fourierEquiv n (w-z))
  rw [LinearEquiv.symm_apply_apply] at he
  have hh : star (w-z) ⬝ᵥ (w-z)=0 := by
    conv_lhs=>lhs;rw [he]
    rw [star_sum]
    simp only [dotProduct,Finset.sum_apply,Pi.star_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    change (∑ψ : AddChar (Site 4 n) ℂ,star (modeNoise ψ (fun e=>fourierEquiv n (w-z) (ψ,e))) ⬝ᵥ (w-z))=0
    simp only [hv,Finset.sum_const_zero]
  exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp hh)

def cellBlockMatrix {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) :
    Matrix (Fin 4) FreeCell ℂ:=LinearMap.toMatrix' (cellBlockL ψ ζ)

lemma cellBlockMatrix_mulVec {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) (a : FreeCell → ℂ) :
    cellBlockMatrix ψ ζ *ᵥ a=cellBlockL ψ ζ a := LinearMap.toMatrix'_mulVec _ _

lemma rootBlockMatrix_mode {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) (a : FreeCell → ℂ) :
    rootBlockMatrix n ζ *ᵥ modeNoise ψ a=linkMode ψ (cellBlockMatrix ψ ζ *ᵥ a) := by
  rw [rootBlockMatrix_mulVec]
  have he : extendL n (modeNoise ψ a)=amplitude ψ (freeProfile a):=extendFree_modeNoise ψ a
  rw [he,blockL_apply,cellBlockMatrix_mulVec]
  funext l
  rw [block_amplitude]
  exact congrArg (fun z : ℂ=>ψ l.1*z) (cellBlockL_apply ψ ζ a l.2).symm

lemma rootBlockMatrix_adjoint_mode {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) (v : Fin 4 → ℂ) :
    (rootBlockMatrix n ζ).conjTranspose *ᵥ linkMode ψ v=
      modeNoise ψ ((cellBlockMatrix ψ ζ).conjTranspose *ᵥ v) := by
  apply eq_of_rootMode_inner n
  intro χ a
  rw [Matrix.dotProduct_mulVec,Matrix.vecMul_conjTranspose,star_star,rootBlockMatrix_mode,
    linkMode_inner,rootMode_inner]
  by_cases h : χ=ψ
  · subst χ
    simp only [ite_true]
    rw [Matrix.dotProduct_mulVec,Matrix.vecMul_conjTranspose,star_star]
  · simp only [h,ite_false,zero_mul]

def cellConditional {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (α : ℝ) (ζ : Fin 4 → ℂ)
    (K : AddChar (Site 4 (doubleIndex n)) ℂ → Matrix (Fin 4) (Fin 4) ℂ) : Matrix FreeCell FreeCell ℂ:=
  aliasMatrix ψ K+(α:ℂ) • ((cellBlockMatrix ψ ζ).conjTranspose*cellBlockMatrix ψ ζ)

theorem conditionalPrecision_mode (n : ℕ) (α : ℝ) (ζ : Fin 4 → ℂ)
    (K : AddChar (Site 4 (doubleIndex n)) ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (ψ : AddChar (Site 4 n) ℂ) (a : FreeCell → ℂ) :
    conditionalPrecision n α ζ (multiplier (doubleIndex n) K) *ᵥ modeNoise ψ a=
      modeNoise ψ (cellConditional ψ α ζ K *ᵥ a) := by
  change (rootRestriction n K+(α:ℂ) • ((rootBlockMatrix n ζ).conjTranspose*rootBlockMatrix n ζ)) *ᵥ modeNoise ψ a=_
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,←Matrix.mulVec_mulVec,rootRestriction_mode,
    rootBlockMatrix_mode,rootBlockMatrix_adjoint_mode]
  rw [cellConditional,Matrix.add_mulVec,Matrix.smul_mulVec,←Matrix.mulVec_mulVec]
  funext i
  obtain ⟨⟨x,e⟩,rfl⟩:=(rootCellEquiv n).symm.surjective i
  simp only [Pi.add_apply,Pi.smul_apply,modeNoise_rootCell,smul_eq_mul]
  ring

def modeL {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) : (FreeCell → ℂ) →ₗ[ℂ] (RootIndex n → ℂ) where
  toFun:=modeNoise ψ
  map_add' a b:=by
    funext i
    obtain ⟨⟨x,e⟩,rfl⟩:=(rootCellEquiv n).symm.surjective i
    simp only [modeNoise_rootCell,Pi.add_apply]
    ring
  map_smul' c a:=by
    funext i
    obtain ⟨⟨x,e⟩,rfl⟩:=(rootCellEquiv n).symm.surjective i
    simp only [modeNoise_rootCell,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

def modeMatrix {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) : Matrix (RootIndex n) FreeCell ℂ:=
  LinearMap.toMatrix' (modeL ψ)

lemma modeMatrix_mulVec {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (a : FreeCell → ℂ) :
    modeMatrix ψ *ᵥ a=modeNoise ψ a:=LinearMap.toMatrix'_mulVec _ _

lemma modeMatrix_injective {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) : Function.Injective (modeMatrix ψ).mulVec := by
  intro a b hab
  rw [modeMatrix_mulVec,modeMatrix_mulVec] at hab
  funext e
  have he:=congrArg (fun z : RootIndex n → ℂ=>z ((rootCellEquiv n).symm (0,e))) hab
  simpa only [modeNoise_rootCell,AddChar.map_zero_eq_one,one_mul] using he

lemma modeMatrix_gram {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) :
    (modeMatrix ψ).conjTranspose*modeMatrix ψ=(Fintype.card (Site 4 n):ℂ) • 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro a
  rw [←Matrix.mulVec_mulVec,modeMatrix_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
  funext e
  change (∑i : RootIndex n,star (modeMatrix ψ i e)*modeNoise ψ a i)=_
  have hm (i : RootIndex n) : modeMatrix ψ i e=modeNoise ψ (Pi.single e (1:ℂ)) i:=rfl
  simp_rw [hm]
  change star (modeNoise ψ (Pi.single e (1:ℂ))) ⬝ᵥ modeNoise ψ a=_
  rw [rootMode_inner]
  simp [dotProduct,Pi.single_apply,apply_ite]

lemma modeMatrix_conditional_congr (n : ℕ) (α : ℝ) (ζ : Fin 4 → ℂ)
    (K : AddChar (Site 4 (doubleIndex n)) ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (ψ : AddChar (Site 4 n) ℂ) :
    (modeMatrix ψ).conjTranspose*conditionalPrecision n α ζ (multiplier (doubleIndex n) K)*modeMatrix ψ=
      (Fintype.card (Site 4 n):ℂ) • cellConditional ψ α ζ K := by
  apply Matrix.ext_iff_mulVec.mpr
  intro a
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,modeMatrix_mulVec,conditionalPrecision_mode]
  rw [←modeMatrix_mulVec ψ (cellConditional ψ α ζ K *ᵥ a),Matrix.mulVec_mulVec,modeMatrix_gram,
    Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec]

theorem cellConditional_posDef (n : ℕ) (α : ℝ) (ζ : Fin 4 → ℂ)
    (K : AddChar (Site 4 (doubleIndex n)) ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (hH : (conditionalPrecision n α ζ (multiplier (doubleIndex n) K)).PosDef)
    (ψ : AddChar (Site 4 n) ℂ) : (cellConditional ψ α ζ K).PosDef := by
  have hp:=hH.conjTranspose_mul_mul_same (modeMatrix_injective ψ)
  rw [modeMatrix_conditional_congr] at hp
  have hn : (0:ℂ)<(Fintype.card (Site 4 n):ℂ):=by
    exact Complex.pos_iff.mpr ⟨Nat.cast_pos.mpr Fintype.card_pos,by simp only [Complex.natCast_im]⟩
  have hi:=hp.smul (inv_pos.mpr hn)
  simpa only [smul_smul,inv_mul_cancel₀ hn.ne',one_smul] using hi

lemma conditionalInverse_mode (n : ℕ) (α : ℝ) (ζ : Fin 4 → ℂ)
    (K : AddChar (Site 4 (doubleIndex n)) ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (hH : (conditionalPrecision n α ζ (multiplier (doubleIndex n) K)).PosDef)
    (ψ : AddChar (Site 4 n) ℂ) (a : FreeCell → ℂ) :
    (conditionalPrecision n α ζ (multiplier (doubleIndex n) K))⁻¹ *ᵥ modeNoise ψ a=
      modeNoise ψ ((cellConditional ψ α ζ K)⁻¹ *ᵥ a) := by
  have hc:=(cellConditional_posDef n α ζ K hH ψ).isUnit
  have hi:=conditionalPrecision_mode n α ζ K ψ ((cellConditional ψ α ζ K)⁻¹ *ᵥ a)
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hc),
    Matrix.one_mulVec] at hi
  have hh:=congrArg (fun z=>((conditionalPrecision n α ζ (multiplier (doubleIndex n) K))⁻¹ *ᵥ z)) hi
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit),
    Matrix.one_mulVec] at hh
  exact hh.symm

def generatedSymbol {n : ℕ} (α : ℝ) (ζ : Fin 4 → ℂ)
    (K : AddChar (Site 4 (doubleIndex n)) ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (ψ : AddChar (Site 4 n) ℂ) : Matrix (Fin 4) (Fin 4) ℂ:=
  (α:ℂ) • 1-(α:ℂ)^2 •
    (cellBlockMatrix ψ ζ*(cellConditional ψ α ζ K)⁻¹*(cellBlockMatrix ψ ζ).conjTranspose)

/-- The actual generated link action has precisely the four-component Schur symbol. -/
theorem eliminatedPrecision_mode (n : ℕ) (α : ℝ) (ζ : Fin 4 → ℂ)
    (K : AddChar (Site 4 (doubleIndex n)) ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (hH : (conditionalPrecision n α ζ (multiplier (doubleIndex n) K)).PosDef)
    (ψ : AddChar (Site 4 n) ℂ) (v : Fin 4 → ℂ) :
    eliminatedPrecision n α ζ (multiplier (doubleIndex n) K) *ᵥ linkMode ψ v=
      linkMode ψ (generatedSymbol α ζ K ψ *ᵥ v) := by
  rw [eliminatedPrecision,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    Matrix.smul_mulVec,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,rootBlockMatrix_adjoint_mode,
    conditionalInverse_mode n α ζ K hH,rootBlockMatrix_mode]
  rw [generatedSymbol,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    Matrix.smul_mulVec,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
  funext l
  simp only [linkMode,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma linkMode_coefficient {n : ℕ} (χ ψ : AddChar (Site 4 n) ℂ) (v : Fin 4 → ℂ) (ν : Fin 4) :
    (∑y : Site 4 n,star (χ y)*linkMode ψ v (y,ν))=
      (if χ=ψ then (Fintype.card (Site 4 n):ℂ) else 0)*v ν := by
  calc
    _=(∑y : Site 4 n,star (χ y)*ψ y)*v ν := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      exact (mul_assoc _ _ _).symm
    _=_ := by rw [sum_star_char]

lemma multiplier_linkMode (n : ℕ) (K : AddChar (Site 4 n) ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (ψ : AddChar (Site 4 n) ℂ) (v : Fin 4 → ℂ) :
    multiplier n K *ᵥ linkMode ψ v=linkMode ψ (K ψ *ᵥ v) := by
  funext l
  rw [multiplier_mulVec]
  simp_rw [linkMode_coefficient]
  have ht (χ : AddChar (Site 4 n) ℂ) :
      χ l.1*∑ν : Fin 4,K χ l.2 ν*((if χ=ψ then (Fintype.card (Site 4 n):ℂ) else 0)*v ν)=
        if χ=ψ then (Fintype.card (Site 4 n):ℂ)*(ψ l.1*(K ψ *ᵥ v) l.2) else 0 := by
    by_cases h : χ=ψ
    · subst χ
      simp only [ite_true,Matrix.mulVec,dotProduct,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ν _
      ring
    · simp only [h,ite_false,zero_mul,mul_zero,Finset.sum_const_zero]
  simp_rw [ht]
  rw [Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ ψ)]
  have hn : (Fintype.card (Site 4 n):ℂ)≠0:=Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [←mul_assoc,inv_mul_cancel₀ hn,one_mul]
  rfl

def linkCoefficients (n : ℕ) (A : Link 4 n → ℂ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) : ℂ:=
  (AddChar.complexBasis (Site 4 n)).equivFun (fun x=>A (x,μ)) ψ

lemma linkMode_decomposition (n : ℕ) (A : Link 4 n → ℂ) :
    A=∑ψ : AddChar (Site 4 n) ℂ,linkMode ψ (linkCoefficients n A ψ) := by
  funext l
  have h:=congrFun ((AddChar.complexBasis (Site 4 n)).equivFun.symm_apply_apply (fun x=>A (x,l.2))) l.1
  rw [Module.Basis.equivFun_symm_apply] at h
  simpa only [Fintype.sum_apply,Pi.smul_apply,AddChar.complexBasis_apply,smul_eq_mul,
    linkMode,linkCoefficients,mul_comm] using h.symm

lemma matrix_eq_of_linkMode (n : ℕ) (M N : Matrix (Link 4 n) (Link 4 n) ℂ)
    (h : ∀ψ : AddChar (Site 4 n) ℂ,∀v : Fin 4 → ℂ,M *ᵥ linkMode ψ v=N *ᵥ linkMode ψ v) : M=N := by
  apply Matrix.ext_iff_mulVec.mpr
  intro A
  change Matrix.toLin' M A=Matrix.toLin' N A
  rw [linkMode_decomposition n A,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun ψ _=>h ψ _)

/-- The full generated physical matrix equals the Fourier multiplier of its computed symbol. -/
theorem eliminatedPrecision_eq_multiplier (n : ℕ) (α : ℝ) (ζ : Fin 4 → ℂ)
    (K : AddChar (Site 4 (doubleIndex n)) ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (hH : (conditionalPrecision n α ζ (multiplier (doubleIndex n) K)).PosDef) :
    eliminatedPrecision n α ζ (multiplier (doubleIndex n) K)=multiplier n (generatedSymbol α ζ K) := by
  apply matrix_eq_of_linkMode n
  intro ψ v
  rw [eliminatedPrecision_mode n α ζ K hH,multiplier_linkMode]

/-! ## Determinants and the full history recursion -/

lemma synthesis_eq_sum_mode (n : ℕ) (c : AddChar (Site 4 n) ℂ → FreeCell → ℂ) :
    synthesisEquiv n c=∑ψ : AddChar (Site 4 n) ℂ,modeNoise ψ (c ψ) :=
  fourierInverse_eq_sum_mode n (fun r=>c r.1 r.2)

lemma conditional_synthesis (n : ℕ) (α : ℝ) (ζ : Fin 4 → ℂ)
    (K : AddChar (Site 4 (doubleIndex n)) ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (c : AddChar (Site 4 n) ℂ → FreeCell → ℂ) :
    conditionalPrecision n α ζ (multiplier (doubleIndex n) K) *ᵥ synthesisEquiv n c=
      synthesisEquiv n (fun ψ=>cellConditional ψ α ζ K *ᵥ c ψ) := by
  change Matrix.toLin' (conditionalPrecision n α ζ (multiplier (doubleIndex n) K)) (synthesisEquiv n c)=_
  rw [synthesis_eq_sum_mode,map_sum,synthesis_eq_sum_mode]
  exact Finset.sum_congr rfl (fun ψ _=>conditionalPrecision_mode n α ζ K ψ (c ψ))

/-- Exact full conditional determinant, with all momentum blocks and no counting factor omitted. -/
theorem det_conditionalPrecision (n : ℕ) (α : ℝ) (ζ : Fin 4 → ℂ)
    (K : AddChar (Site 4 (doubleIndex n)) ℂ → Matrix (Fin 4) (Fin 4) ℂ) :
    (conditionalPrecision n α ζ (multiplier (doubleIndex n) K)).det=
      ∏ψ : AddChar (Site 4 n) ℂ,(cellConditional ψ α ζ K).det := by
  let H:=conditionalPrecision n α ζ (multiplier (doubleIndex n) K)
  let S:=synthesisEquiv n
  have he : (S.symm.toLinearMap.comp ((Matrix.toLin' H).comp S.toLinearMap))=
      LinearMap.pi (fun ψ : AddChar (Site 4 n) ℂ=>
        (Matrix.toLin' (cellConditional ψ α ζ K)).comp (LinearMap.proj ψ)) := by
    apply LinearMap.ext
    intro c
    change S.symm (H *ᵥ S c)=_
    rw [conditional_synthesis,LinearEquiv.symm_apply_apply]
    rfl
  calc
    H.det=(Matrix.toLin' H).det := by
      simpa only [LinearMap.toMatrix'_toLin'] using LinearMap.det_toMatrix' (Matrix.toLin' H)
    _=(S.symm.toLinearMap.comp ((Matrix.toLin' H).comp S.toLinearMap)).det :=
      (LinearMap.det_conj (Matrix.toLin' H) S.symm).symm
    _=_ := by
      rw [he,LinearMap.det_pi]
      apply Finset.prod_congr rfl
      intro ψ _
      simpa only [LinearMap.toMatrix'_toLin'] using (LinearMap.det_toMatrix' (Matrix.toLin' (cellConditional ψ α ζ K))).symm

lemma eq_of_linkMode_inner (n : ℕ) (w z : Link 4 n → ℂ)
    (h : ∀ψ : AddChar (Site 4 n) ℂ,∀a : Fin 4 → ℂ,
      star (linkMode ψ a) ⬝ᵥ w=star (linkMode ψ a) ⬝ᵥ z) : w=z := by
  have hv : ∀ψ : AddChar (Site 4 n) ℂ,∀a : Fin 4 → ℂ,
      star (linkMode ψ a) ⬝ᵥ (w-z)=0 := by
    intro ψ a
    rw [dotProduct_sub,h ψ a,sub_self]
  have hh : star (w-z) ⬝ᵥ (w-z)=0 := by
    conv_lhs=>lhs;rw [linkMode_decomposition n (w-z)]
    rw [star_sum]
    simp only [dotProduct,Finset.sum_apply,Pi.star_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    change (∑ψ : AddChar (Site 4 n) ℂ,star (linkMode ψ (linkCoefficients n (w-z) ψ)) ⬝ᵥ (w-z))=0
    simp only [hv,Finset.sum_const_zero]
  exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp hh)

def planeMode {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (a : Plane 4 → ℂ) : Plaquette 4 n → ℂ:=
  fun e=>ψ e.1*a e.2

lemma planeMode_inner {n : ℕ} (ψ χ : AddChar (Site 4 n) ℂ) (a b : Plane 4 → ℂ) :
    star (planeMode ψ a) ⬝ᵥ planeMode χ b=
      (if ψ=χ then (Fintype.card (Site 4 n):ℂ) else 0)*(star a ⬝ᵥ b) := by
  change (∑e : Plaquette 4 n,star (planeMode ψ a e)*planeMode χ b e)=_
  rw [Fintype.sum_prod_type]
  exact sum_mode_inner ψ χ a b

def planeSymbolL {n : ℕ} (ζ : Fin 4 → ℂ) (ψ : AddChar (Site 4 n) ℂ) :
    (Fin 4 → ℂ) →ₗ[ℂ] (Plane 4 → ℂ):=
  LinearMap.pi (fun p=>LinearMap.proj p.1.1+(ζ p.1.1*ψ (step p.1.1)) • LinearMap.proj p.1.2-
    (ζ p.1.2*ψ (step p.1.2)) • LinearMap.proj p.1.1-LinearMap.proj p.1.2)

def planeSymbol {n : ℕ} (ζ : Fin 4 → ℂ) (ψ : AddChar (Site 4 n) ℂ) : Matrix (Plane 4) (Fin 4) ℂ:=
  LinearMap.toMatrix' (planeSymbolL ζ ψ)

lemma planeSymbol_mulVec {n : ℕ} (ζ : Fin 4 → ℂ) (ψ : AddChar (Site 4 n) ℂ) (a : Fin 4 → ℂ) :
    planeSymbol ζ ψ *ᵥ a=planeSymbolL ζ ψ a := LinearMap.toMatrix'_mulVec _ _

lemma curlMatrix_linkMode {n : ℕ} (ζ : Fin 4 → ℂ) (ψ : AddChar (Site 4 n) ℂ) (a : Fin 4 → ℂ) :
    curlMatrix n ζ *ᵥ linkMode ψ a=planeMode ψ (planeSymbol ζ ψ *ᵥ a) := by
  have hc: curlMatrix n ζ *ᵥ linkMode ψ a=curlL ζ (linkMode ψ a):=LinearMap.toMatrix'_mulVec _ _
  rw [hc,planeSymbol_mulVec]
  funext p
  simp only [curlL_apply,MaxwellAveragedBackground.curlAt,linkMode,planeMode,
    AddChar.map_add_eq_mul,planeSymbolL,LinearMap.pi_apply,LinearMap.sub_apply,
    LinearMap.add_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
  ring

def maxwellSymbol {n : ℕ} (ζ : Fin 4 → ℂ) (ψ : AddChar (Site 4 n) ℂ) : Matrix (Fin 4) (Fin 4) ℂ:=
  (planeSymbol ζ ψ).conjTranspose*planeSymbol ζ ψ

lemma maxwellPrecision_mode (n : ℕ) (ζ : Fin 4 → ℂ) (ψ : AddChar (Site 4 n) ℂ) (v : Fin 4 → ℂ) :
    maxwellPrecision n ζ *ᵥ linkMode ψ v=linkMode ψ (maxwellSymbol ζ ψ *ᵥ v) := by
  apply eq_of_linkMode_inner n
  intro χ a
  rw [maxwellPrecision,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_conjTranspose,
    star_star,curlMatrix_linkMode,curlMatrix_linkMode,planeMode_inner,linkMode_inner]
  by_cases h : χ=ψ
  · subst χ
    simp only [ite_true,maxwellSymbol]
    rw [←Matrix.mulVec_mulVec]
    congr 1
    symm
    rw [Matrix.dotProduct_mulVec,Matrix.vecMul_conjTranspose,star_star]
  · simp only [h,ite_false,zero_mul]

theorem maxwellPrecision_eq_multiplier (n : ℕ) (ζ : Fin 4 → ℂ) :
    maxwellPrecision n ζ=multiplier n (maxwellSymbol ζ) := by
  apply matrix_eq_of_linkMode n
  intro ψ v
  rw [maxwellPrecision_mode,multiplier_linkMode]

/-- The complete recursive Fourier determinant product, with every generated action retained. -/
def symbolProduct (n : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ) : (j : ℕ) →
    (AddChar (Site 4 (scaleIndex n (j+1))) ℂ → Matrix (Fin 4) (Fin 4) ℂ) → ℂ
  | 0,K=>∏ψ : AddChar (Site 4 n) ℂ,(cellConditional ψ α (fun μ=>(u 1 μ)^2) K).det
  | j+1,K=>(∏ψ : AddChar (Site 4 (scaleIndex n (j+1))) ℂ,
      (cellConditional ψ α (fun μ=>(u (j+2) μ)^2) K).det)*
    symbolProduct n α u j (generatedSymbol α (fun μ=>(u (j+2) μ)^2) K)

theorem determinantProduct_multiplier (n : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ) : ∀j
    (K : AddChar (Site 4 (scaleIndex n (j+1))) ℂ → Matrix (Fin 4) (Fin 4) ℂ),
    (historyPrecision n j α u (multiplier (scaleIndex n (j+1)) K)).PosDef →
      determinantProduct n α u j (multiplier (scaleIndex n (j+1)) K)=symbolProduct n α u j K := by
  intro j
  induction j with
  | zero=>
    intro K _
    simp only [determinantProduct,symbolProduct]
    exact det_conditionalPrecision n α (fun μ=>(u 1 μ)^2) K
  | succ j ih=>
    intro K h
    have hH:=conditionalPrecision_posDef n j α u (multiplier (scaleIndex n (j+2)) K) h
    have hK:=eliminatedPrecision_eq_multiplier (scaleIndex n (j+1)) α (fun μ=>(u (j+2) μ)^2) K hH
    have hR:=historyPrecision_eliminated_posDef n j α u (multiplier (scaleIndex n (j+2)) K) h
    erw [hK] at hR
    have hi:=ih (generatedSymbol α (fun μ=>(u (j+2) μ)^2) K) hR
    simp only [determinantProduct,symbolProduct]
    erw [det_conditionalPrecision,hK]
    exact congrArg (fun z : ℂ=>(∏ψ : AddChar (Site 4 (scaleIndex n (j+1))) ℂ,
      (cellConditional ψ α (fun μ=>(u (j+2) μ)^2) K).det)*z) hi

/-- Exact all-depth finite Fourier/Schur dictionary for the actual Wilson Haar tangent. -/
theorem chargedDeterminant_eq_symbolProduct {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    chargedDeterminant n j α (fun k μ=>(b k μ:ℂ))=
      symbolProduct n α (fun k μ=>(b k μ:ℂ)) j
        (maxwellSymbol (fun μ=>(b (j+1) μ:ℂ)^2)) := by
  have hg:=gramMatrix_eq_historyPrecision hα.le n j (fun k μ=>(b k μ:ℂ))
  have hM:=hg ▸ gramMatrix_posDef hα n j b hb
  rw [maxwellPrecision_eq_multiplier] at hM
  unfold chargedDeterminant
  rw [maxwellPrecision_eq_multiplier]
  exact determinantProduct_multiplier n α _ j _ hM

/-- The actual normalized nonlinear Haar limit uses the complete recursive Fourier product. -/
theorem tendsto_generatedFreeEnergy_symbolProduct {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    Tendsto (fun t : ℝ=>SU2WilsonAveragedLaplace.generatedFreeEnergy n j ((t^2)⁻¹) α (circleFamily n b 0))
      (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 (Real.log (symbolProduct n α (fun k μ=>(b k μ:ℂ)) j
          (maxwellSymbol (fun μ=>(b (j+1) μ:ℂ)^2))).re-
        Real.log (symbolProduct n α (fun _ _=>1) j (maxwellSymbol (fun _=>1))).re)) := by
  have h:=tendsto_generatedFreeEnergy_schur hα n j b hb
  have h1:=chargedDeterminant_eq_symbolProduct hα n j (fun _ _=>1) (by intros;simp)
  simp only [Circle.coe_one,one_pow] at h1
  rw [chargedDeterminant_eq_symbolProduct hα n j b hb,h1] at h
  exact h

/-! ## Explicit momentum aliases and phases -/

lemma doubleSite_eq_zero (n : ℕ) (x : Site 4 n) : doubleSite x=0 ↔ x=0 := by
  have h0 : doubleSite (0 : Site 4 n)=0:=(doublingHom n).map_zero
  constructor
  · intro h
    exact doubleSite_injective (h.trans h0.symm)
  · rintro rfl
    exact h0

/-- Every coarse character has exactly sixteen fine extensions on the four-dimensional doubled torus. -/
theorem aliasFiber_card (n : ℕ) (ψ : AddChar (Site 4 n) ℂ) :
    Fintype.card {χ : AddChar (Site 4 (doubleIndex n)) ℂ // restrictChar χ=ψ}=16 := by
  let c:=Fintype.card {χ : AddChar (Site 4 (doubleIndex n)) ℂ // restrictChar χ=ψ}
  have hc : (∑χ : AddChar (Site 4 (doubleIndex n)) ℂ,
      if restrictChar χ=ψ then (Fintype.card (Site 4 n):ℂ) else 0)=
        (Fintype.card (Site 4 n):ℂ)*(c:ℂ) := by
    simp only [c,Fintype.card_subtype,Finset.sum_ite,Finset.sum_const_zero,add_zero,
      Finset.sum_const,nsmul_eq_mul]
    ring
  have he : (Fintype.card (Site 4 n):ℂ)*(c:ℂ)=(Fintype.card (Site 4 (doubleIndex n)):ℂ) := by
    rw [←hc]
    simp_rw [←sum_star_char]
    change (∑χ : AddChar (Site 4 (doubleIndex n)) ℂ,∑x : Site 4 n,
      star (χ (doubleSite x))*ψ x)=_
    rw [Finset.sum_comm]
    calc
      _=∑x : Site 4 n,star (∑χ : AddChar (Site 4 (doubleIndex n)) ℂ,χ (doubleSite x))*ψ x := by
        simp only [star_sum,Finset.sum_mul]
      _=∑x : Site 4 n,if x=0 then (Fintype.card (Site 4 (doubleIndex n)):ℂ) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        rw [AddChar.sum_apply_eq_ite]
        simp only [doubleSite_eq_zero]
        by_cases h : x=0
        · subst x
          simp only [ite_true,AddChar.map_zero_eq_one,star_natCast,mul_one]
        · simp only [h,ite_false,star_zero,zero_mul]
      _=_ := by simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [card_fine_sites,Nat.cast_mul,Nat.cast_ofNat] at he
  have hn : (Fintype.card (Site 4 n):ℂ)≠0:=Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcast : (c:ℂ)=16:=mul_left_cancel₀ hn he
  exact_mod_cast hcast

lemma char_sum {G ι : Type*} [AddCommMonoid G] (χ : AddChar G ℂ) (s : Finset ι) (f : ι → G) :
    χ (∑i ∈ s,f i)=∏i ∈ s,χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simp only [Finset.sum_empty,AddChar.map_zero_eq_one,Finset.prod_empty]
  | @insert i s hi ih=>rw [Finset.sum_insert hi,Finset.prod_insert hi,AddChar.map_add_eq_mul,ih]

lemma site_sum_steps (n : ℕ) (x : Site 4 n) : x=∑μ : Fin 4,(x μ).val • step μ := by
  funext ν
  simp only [Finset.sum_apply,Pi.smul_apply,step,smul_ite,smul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]

lemma char_eq_prod_steps {n : ℕ} (χ : AddChar (Site 4 n) ℂ) (x : Site 4 n) :
    χ x=∏μ : Fin 4,(χ (step μ))^((x μ).val) := by
  conv_lhs=>rw [site_sum_steps n x,char_sum]
  simp only [AddChar.map_nsmul_eq_pow]

lemma char_ext_steps {n : ℕ} (ψ χ : AddChar (Site 4 n) ℂ)
    (h : ∀μ : Fin 4,ψ (step μ)=χ (step μ)) : ψ=χ := by
  apply DFunLike.ext
  intro x
  rw [char_eq_prod_steps ψ x,char_eq_prod_steps χ x]
  exact Finset.prod_congr rfl (fun μ _=>congrArg (fun z : ℂ=>z^((x μ).val)) (h μ))

lemma restrictChar_step {n : ℕ} (χ : AddChar (Site 4 (doubleIndex n)) ℂ) (μ : Fin 4) :
    restrictChar χ (step μ)=(χ (step μ))^2 := by
  change χ (doubleSite (step μ))=_
  rw [doubleSite_step,AddChar.map_add_eq_mul,pow_two]

lemma offset_sum_steps (n : ℕ) (ε : Cell.Corner) : offset n ε=∑μ : Fin 4,(ε μ).val • step μ := by
  funext ν
  simp [offset,step,nsmul_eq_mul]

lemma char_offset {n : ℕ} (χ : AddChar (Site 4 (doubleIndex n)) ℂ) (ε : Cell.Corner) :
    χ (offset n ε)=∏μ : Fin 4,(χ (step μ))^((ε μ).val) := by
  rw [offset_sum_steps,char_sum]
  simp only [AddChar.map_nsmul_eq_pow]

def aliasMomentum (n : ℕ) (p : Site 4 n) (ε : Cell.Corner) : Site 4 (doubleIndex n):=
  fun μ=>((p μ).val+(n+3)*(ε μ).val:ℕ)

lemma aliasMomentum_val (n : ℕ) (p : Site 4 n) (ε : Cell.Corner) (μ : Fin 4) :
    (aliasMomentum n p ε μ).val=(p μ).val+(n+3)*(ε μ).val := by
  rw [aliasMomentum,ZMod.val_natCast,Nat.mod_eq_of_lt]
  have hp:=(p μ).val_lt
  have he:=(ε μ).isLt
  dsimp only [doubleIndex]
  nlinarith

lemma aliasMomentum_injective (n : ℕ) (p : Site 4 n) : Function.Injective (aliasMomentum n p) := by
  intro ε δ h
  funext μ
  apply Fin.ext
  have he:=congrArg (fun r : Site 4 (doubleIndex n)=>(r μ).val) h
  rw [aliasMomentum_val,aliasMomentum_val] at he
  exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel he)

lemma zmod_natCast_one (N r : ℕ) [NeZero N] :
    (AddChar.zmod N (r:ZMod N) 1:ℂ)=(Circle.exp (2*Real.pi*((r:ℝ)/(N:ℝ))):ℂ) := by
  have h:=congrArg (fun z : Circle=>(z:ℂ)) (AddChar.zmod_intCast N (r:ℤ) 1)
  simpa only [Int.cast_natCast,Int.cast_one,mul_one] using h

lemma aliasMomentum_step (n : ℕ) (p : Site 4 n) (ε : Cell.Corner) (μ : Fin 4) :
    momentumChar (doubleIndex n) (aliasMomentum n p ε) (step μ)=
      (Circle.exp (Real.pi*((p μ).val/(n+3:ℝ))):ℂ)*(-1:ℂ)^((ε μ).val) := by
  rw [momentumChar_step]
  change (AddChar.zmod (doubleIndex n+3) (((p μ).val+(n+3)*(ε μ).val:ℕ):ZMod (doubleIndex n+3)) 1:ℂ)=_
  rw [zmod_natCast_one]
  have hL : 2*(n:ℝ)+3+3=2*(n+3:ℝ):=by ring
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  erw [hL]
  have hn : (n+3:ℝ)≠0:=by positivity
  have ha : 2*Real.pi*(((p μ).val+(n+3:ℝ)*(ε μ).val)/(2*(n+3:ℝ)))=
      Real.pi*((p μ).val/(n+3:ℝ))+(ε μ).val*Real.pi := by field_simp [hn]
  rw [ha,Circle.exp_add,Circle.coe_mul,Circle.exp_natCast_mul,Circle.coe_pow]
  have hp : (Circle.exp Real.pi:ℂ)=(-1:ℂ):=by rw [Circle.coe_exp,Complex.exp_pi_mul_I]
  rw [hp]

lemma momentumChar_step_exp (n : ℕ) (p : Site 4 n) (μ : Fin 4) :
    momentumChar n p (step μ)=(Circle.exp (2*Real.pi*((p μ).val/(n+3:ℝ))):ℂ) := by
  rw [momentumChar_step]
  have h:=zmod_natCast_one (n+3) (p μ).val
  simpa only [ZMod.natCast_zmod_val,Nat.cast_add,Nat.cast_ofNat] using h

lemma aliasMomentum_restrict (n : ℕ) (p : Site 4 n) (ε : Cell.Corner) :
    restrictChar (momentumChar (doubleIndex n) (aliasMomentum n p ε))=momentumChar n p := by
  apply char_ext_steps
  intro μ
  rw [restrictChar_step,aliasMomentum_step,mul_pow,momentumChar_step_exp]
  have hs : ((-1:ℂ)^((ε μ).val))^2=1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  rw [hs,mul_one]
  have hr : (Circle.exp (Real.pi*((p μ).val/(n+3:ℝ))))^2=
      Circle.exp (2*Real.pi*((p μ).val/(n+3:ℝ))) := by
    rw [←Circle.exp_natCast_mul]
    congr 1
    ring
  exact congrArg (fun z : Circle=>(z:ℂ)) hr

/-- Explicit sixteen aliases p+L epsilon, with no omitted or duplicated fine character. -/
def aliasEquiv (n : ℕ) (p : Site 4 n) : Cell.Corner ≃
    {χ : AddChar (Site 4 (doubleIndex n)) ℂ // restrictChar χ=momentumChar n p} :=
  Equiv.ofBijective (fun ε=>⟨momentumChar (doubleIndex n) (aliasMomentum n p ε),aliasMomentum_restrict n p ε⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro ε δ h
      apply aliasMomentum_injective n p
      apply momentumChar_injective (doubleIndex n)
      exact congrArg Subtype.val h,by rw [aliasFiber_card];decide⟩)

lemma aliasMomentum_offset (n : ℕ) (p : Site 4 n) (ε δ : Cell.Corner) :
    momentumChar (doubleIndex n) (aliasMomentum n p ε) (offset n δ)=
      ∏μ : Fin 4,((Circle.exp (Real.pi*((p μ).val/(n+3:ℝ))):ℂ)*(-1:ℂ)^((ε μ).val))^((δ μ).val) := by
  rw [char_offset]
  exact Finset.prod_congr rfl (fun μ _=>by rw [aliasMomentum_step])

/-- The actual alias matrix has precisely the explicit sixteen-momentum formula. -/
theorem aliasMatrix_momentum (n : ℕ) (p : Site 4 n)
    (K : AddChar (Site 4 (doubleIndex n)) ℂ → Matrix (Fin 4) (Fin 4) ℂ) (e f : FreeCell) :
    aliasMatrix (momentumChar n p) K e f=
      (1/16:ℂ)*∑ε : Cell.Corner,
        let χ:=momentumChar (doubleIndex n) (aliasMomentum n p ε)
        χ (offset n e.val.1)*star (χ (offset n f.val.1))*K χ e.val.2 f.val.2 := by
  let g (χ : AddChar (Site 4 (doubleIndex n)) ℂ):=
    χ (offset n e.val.1)*star (χ (offset n f.val.1))*K χ e.val.2 f.val.2
  have hfilter : (∑χ : AddChar (Site 4 (doubleIndex n)) ℂ,
      if restrictChar χ=momentumChar n p then g χ else 0)=
        ∑χ : {χ : AddChar (Site 4 (doubleIndex n)) ℂ // restrictChar χ=momentumChar n p},g χ.val := by
    simp only [Finset.sum_ite,Finset.sum_const_zero,add_zero]
    exact Finset.sum_subtype (Finset.univ.filter (fun χ=>restrictChar χ=momentumChar n p))
      (by intro χ;simp only [Finset.mem_filter,Finset.mem_univ,true_and]) g
  change (1/16:ℂ)*(∑χ : AddChar (Site 4 (doubleIndex n)) ℂ,
    if restrictChar χ=momentumChar n p then g χ else 0)=_
  rw [hfilter]
  congr 1
  exact (Equiv.sum_comp (aliasEquiv n p)
    (fun χ : {χ : AddChar (Site 4 (doubleIndex n)) ℂ // restrictChar χ=momentumChar n p}=>g χ.val)).symm

/-! ## Agreement with the original cell Gram matrix -/

def cellCurlMatrix {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) :
    Matrix (Cell.Corner × Plane 4) FreeCell ℂ:=LinearMap.toMatrix' (cellCurlL ψ ζ)

lemma cellCurlMatrix_mulVec {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) (a : FreeCell → ℂ) :
    cellCurlMatrix ψ ζ *ᵥ a=cellCurlL ψ ζ a:=LinearMap.toMatrix'_mulVec _ _

lemma physicalCurl_mode_inner (n : ℕ) (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) (a b : FreeCell → ℂ) :
    star (curlL ζ (amplitude ψ (freeProfile a))) ⬝ᵥ curlL ζ (amplitude ψ (freeProfile b))=
      (Fintype.card (Site 4 n):ℂ)*(star (cellCurlL ψ ζ a) ⬝ᵥ cellCurlL ψ ζ b) := by
  have hu (x : Site 4 n) : star (ψ x)*ψ x=1 := by
    rw [←cast_norm_sq,AddChar.norm_apply]
    norm_num
  change (∑p : Plaquette 4 (doubleIndex n),star (curlL ζ (amplitude ψ (freeProfile a)) p)*
    curlL ζ (amplitude ψ (freeProfile b)) p)=_
  rw [Fintype.sum_prod_type,←Equiv.sum_comp (WilsonMaxwellBlock.siteEquiv n)]
  simp only [WilsonMaxwellBlock.siteEquiv,Equiv.coe_fn_mk,Fintype.sum_prod_type]
  simp_rw [curlL_apply,curl_amplitude,embed_corner_lowerSite,embed_corner_parity,star_mul]
  have ht (x : Site 4 n) (ε : Cell.Corner) (p : Plane 4) :
      (star (cellCurl ψ ζ (freeProfile a) ε p.1.1 p.1.2)*star (ψ x))*
        (ψ x*cellCurl ψ ζ (freeProfile b) ε p.1.1 p.1.2)=
        star (cellCurl ψ ζ (freeProfile a) ε p.1.1 p.1.2)*cellCurl ψ ζ (freeProfile b) ε p.1.1 p.1.2 := by
    calc
      _=(star (ψ x)*ψ x)*(star (cellCurl ψ ζ (freeProfile a) ε p.1.1 p.1.2)*
          cellCurl ψ ζ (freeProfile b) ε p.1.1 p.1.2):=by ring
      _=_:=by rw [hu,one_mul]
  simp only [ht]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  refine congrArg (fun z : ℂ => (Fintype.card (Site 4 n) : ℂ) * z) ?_
  change _=∑r : Cell.Corner × Plane 4,star (cellCurlL ψ ζ a r)*cellCurlL ψ ζ b r
  rw [Fintype.sum_prod_type]
  simp only [cellCurlL_apply]

lemma matrix_eq_of_star_pairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℂ) (h : ∀a b : ι → ℂ,star a ⬝ᵥ (M *ᵥ b)=star a ⬝ᵥ (N *ᵥ b)) : M=N := by
  apply Matrix.ext_iff_mulVec.mpr
  intro b
  funext i
  have he:=h (Pi.single i (1:ℂ)) b
  simpa only [dotProduct,Pi.star_apply,Pi.single_apply,apply_ite,star_one,star_zero,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using he

/-- The first aliased physical Maxwell action is exactly the complete 96-row cell curl Gram matrix. -/
theorem aliasMatrix_maxwell (n : ℕ) (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) :
    aliasMatrix ψ (maxwellSymbol ζ)=(cellCurlMatrix ψ ζ).conjTranspose*cellCurlMatrix ψ ζ := by
  apply matrix_eq_of_star_pairing
  intro a b
  have hi:=rootMode_inner ψ ψ a (aliasMatrix ψ (maxwellSymbol ζ) *ᵥ b)
  simp only [ite_true] at hi
  have he : star (modeNoise ψ a) ⬝ᵥ (rootRestriction n (maxwellSymbol ζ) *ᵥ modeNoise ψ b)=
      (Fintype.card (Site 4 n):ℂ)*(star (cellCurlL ψ ζ a) ⬝ᵥ cellCurlL ψ ζ b) := by
    rw [rootRestriction,←maxwellPrecision_eq_multiplier,maxwellPrecision,
      ←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
      Matrix.vecMul_conjTranspose,star_star]
    have hEa : extendMatrix n *ᵥ modeNoise ψ a=amplitude ψ (freeProfile a) :=
      (LinearMap.toMatrix'_mulVec (extendL n) _).trans (extendFree_modeNoise ψ a)
    have hEb : extendMatrix n *ᵥ modeNoise ψ b=amplitude ψ (freeProfile b) :=
      (LinearMap.toMatrix'_mulVec (extendL n) _).trans (extendFree_modeNoise ψ b)
    rw [hEa,hEb]
    rw [←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_conjTranspose,star_star]
    have hCa : curlMatrix (doubleIndex n) ζ *ᵥ amplitude ψ (freeProfile a)=
        curlL ζ (amplitude ψ (freeProfile a)):=LinearMap.toMatrix'_mulVec _ _
    have hCb : curlMatrix (doubleIndex n) ζ *ᵥ amplitude ψ (freeProfile b)=
        curlL ζ (amplitude ψ (freeProfile b)):=LinearMap.toMatrix'_mulVec _ _
    rw [hCa,hCb]
    exact physicalCurl_mode_inner n ψ ζ a b
  rw [rootRestriction_mode,hi] at he
  have hn : (Fintype.card (Site 4 n):ℂ)≠0:=Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hs:=mul_left_cancel₀ hn he
  calc
    _=star (cellCurlL ψ ζ a) ⬝ᵥ cellCurlL ψ ζ b := hs
    _=_ := by
      symm
      rw [←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_conjTranspose,star_star,
        cellCurlMatrix_mulVec,cellCurlMatrix_mulVec]

lemma cellRowMatrix_stack {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) (α : ℝ) :
    cellRowMatrix ψ ζ α=stack (cellCurlMatrix ψ ζ) ((Real.sqrt α:ℂ) • cellBlockMatrix ψ ζ) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro a
  rw [cellRowMatrix_mulVec,stack_mulVec,cellCurlMatrix_mulVec,Matrix.smul_mulVec,cellBlockMatrix_mulVec]
  funext r
  cases r <;> rfl

/-- The recursively defined conditional cell starts with the exact existing one-step Wilson cell Gram. -/
theorem cellConditional_maxwell_eq_cellGram {α : ℝ} (hα : 0≤α) (n : ℕ)
    (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) :
    cellConditional ψ α ζ (maxwellSymbol ζ)=cellGram ψ ζ α := by
  rw [cellConditional,aliasMatrix_maxwell,cellGram,cellRowMatrix_stack,stack_gram,smul_gram,
    sqrt_star_mul hα]

/-! ## The calibrated flat toron -/

/-- A negative computed complete Fourier product gives actual negative free energies at arbitrarily large beta. -/
theorem frequently_negative_of_symbol_log_lt {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (hd : Real.log (symbolProduct n α (fun k μ=>(b k μ:ℂ)) j
          (maxwellSymbol (fun μ=>(b (j+1) μ:ℂ)^2))).re-
        Real.log (symbolProduct n α (fun _ _=>1) j (maxwellSymbol (fun _=>1))).re<0) :
    ∃ᶠβ : ℝ in atTop,SU2WilsonAveragedLaplace.generatedFreeEnergy n j β α (circleFamily n b 0)<0 := by
  apply frequently_negative_of_chargedDeterminant_lt hα n j b hb
  have h1:=det_gramMatrix hα n j (fun _ _=>1) (by intros;simp)
  simp only [Circle.coe_one] at h1
  have hp:=gramMatrix_det_re_pos hα n j (fun _ _=>1) (by intros;simp)
  simp only [Circle.coe_one] at hp
  rw [h1] at hp
  by_contra hn
  have hl:=Real.log_le_log hp (le_of_not_gt hn)
  have he1:=chargedDeterminant_eq_symbolProduct hα n j (fun _ _=>1) (by intros;simp)
  simp only [Circle.coe_one,one_pow] at he1
  rw [chargedDeterminant_eq_symbolProduct hα n j b hb,he1] at hl
  exact not_lt_of_ge hl (sub_lt_zero.mp hd)

/-- The side-three flat toron used by the exact interval diagnostic. -/
def calibrationAngles : Fin 4 → ℝ:=fun μ=>if μ=0 then Real.pi/6 else 0

def calibrationCorrection (α : ℝ) : ℝ:=
  Real.log (symbolProduct 0 α (fun k μ=>(circleRoots calibrationAngles k μ:ℂ)) 1
      (maxwellSymbol (fun μ=>(circleRoots calibrationAngles 2 μ:ℂ)^2))).re-
    Real.log (symbolProduct 0 α (fun _ _=>1) 1 (maxwellSymbol (fun _=>1))).re

theorem calibration_flat (n : ℕ) : SU2WilsonAssembly.ScaleTwo.totalAction n
    (circleFamily n (circleRoots calibrationAngles) 0)=0 :=
  circleFamily_flat n (circleRoots calibrationAngles) 0

/-- No numerical determinant inequality is assumed in the concrete actual Haar limit. -/
theorem tendsto_calibrationCorrection {α : ℝ} (hα : 0<α) :
    Tendsto (fun t : ℝ=>SU2WilsonAveragedLaplace.generatedFreeEnergy 0 1 ((t^2)⁻¹) α
      (circleFamily 0 (circleRoots calibrationAngles) 0)) (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 (calibrationCorrection α)) :=
  tendsto_generatedFreeEnergy_symbolProduct hα 0 1 (circleRoots calibrationAngles) (circleRoots_square calibrationAngles)

/-- The numerical inequality remains an explicit premise, separate from the actual nonlinear consequence. -/
theorem calibration_frequently_negative {α : ℝ} (hα : 0<α) (hd : calibrationCorrection α<0) :
    ∃ᶠβ : ℝ in atTop,SU2WilsonAveragedLaplace.generatedFreeEnergy 0 1 β α
      (circleFamily 0 (circleRoots calibrationAngles) 0)<0 :=
  frequently_negative_of_symbol_log_lt hα 0 1 (circleRoots calibrationAngles)
    (circleRoots_square calibrationAngles) hd

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedAlias
