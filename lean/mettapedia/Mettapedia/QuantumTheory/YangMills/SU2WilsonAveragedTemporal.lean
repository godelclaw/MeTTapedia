import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussianNoise
import Mettapedia.ProbabilityTheory.GaussianCyclicElimination

/-!
# Exact temporal resolvents of the averaged Wilson Gaussian tangent

Every finest character in the actual repeated block occurs exactly once.
The complete raw filter is the geometric cell mean times the ordered-path
mean, with its exact dyadic normalization. Reindexing the finest fiber gives
four independent cyclic alias coordinates.

Summing the time coordinate retains every spatial alias and the squared
weight of the time-directed link. The resulting three-dimensional matrix
has an exact constant term, center pole and positive massive residues.
Every massive residue has an explicit two-row Gram factor. Its determinant
is exactly the existing complete four-component scalar gauge factor, and
the kernel noise remains explicit with its original alpha convention.

The quotient formulas assume unit phases with every coarse component
nontrivial. Degenerate phases and physical harmonic modes are not inverted
here. These Gaussian identities do not prove twisted determinant ordering
or a nonlinear finite-temperature relative-entropy estimate.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
open Finset
open scoped Classical Matrix ComplexOrder
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedTemporal
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonAveragedFourier SU2WilsonAveragedAlias
open SU2WilsonAveragedGaugeCoordinates SU2WilsonAveragedGaugePropagator
open SU2WilsonAveragedPropagatorChain SU2WilsonAveragedGaussianNoise
open Mettapedia.ProbabilityTheory.GaussianCyclicElimination

def longRestrictChar (n : ℕ) : (J : ℕ) → AddChar (Site 4 (scaleIndex n J)) ℂ → AddChar (Site 4 n) ℂ
  | 0,χ=>χ
  | J+1,χ=>longRestrictChar n J (restrictChar χ)

abbrev LongFiber (n J : ℕ) (ψ : AddChar (Site 4 n) ℂ) :=
  {χ : AddChar (Site 4 (scaleIndex n J)) ℂ // longRestrictChar n J χ=ψ}

def longFiberSuccEquiv (n J : ℕ) (ψ : AddChar (Site 4 n) ℂ) :
    LongFiber n (J+1) ψ ≃ Σξ : LongFiber n J ψ,CharFiber (scaleIndex n J) ξ.val where
  toFun χ:=⟨⟨restrictChar χ.val,χ.property⟩,⟨χ.val,rfl⟩⟩
  invFun ξ:=⟨ξ.2.val,by
    change longRestrictChar n J (restrictChar ξ.2.val)=ψ
    rw [ξ.2.property]
    exact ξ.1.property⟩
  left_inv χ:=rfl
  right_inv:=by
    rintro ⟨⟨ξ,hξ⟩,χ,hχ⟩
    cases hχ
    rfl

lemma longFiber_card (n : ℕ) (ψ : AddChar (Site 4 n) ℂ) :
    ∀J,Fintype.card (LongFiber n J ψ)=16^J := by
  intro J
  induction J with
  | zero=>simp [LongFiber,longRestrictChar]
  | succ J ih=>
    rw [Fintype.card_congr (longFiberSuccEquiv n J ψ),Fintype.card_sigma]
    simp only [CharFiber,aliasFiber_card,sum_const,card_univ,nsmul_eq_mul,ih,pow_succ,Nat.cast_id]

lemma longRestrictChar_step (n : ℕ) : ∀J (χ : AddChar (Site 4 (scaleIndex n J)) ℂ) (μ : Fin 4),
    longRestrictChar n J χ (step μ)=(χ (step μ))^(2^J) := by
  intro J
  induction J with
  | zero=>
    intro χ μ
    change χ (step μ)=(χ (step μ))^1
    exact (pow_one _).symm
  | succ J ih=>
    intro χ μ
    rw [longRestrictChar,ih,restrictChar_step,←pow_mul,pow_succ]
    congr 1
    exact Nat.mul_comm _ _

lemma chargedPhase_power (u : ℕ → Fin 4 → ℂ) (hu : ∀k μ,(u (k+1) μ)^2=u k μ) :
    ∀J (μ : Fin 4),((u J μ)^2)^(2^J)=(u 0 μ)^2 := by
  intro J
  induction J with
  | zero=>intro μ;simp only [pow_zero,pow_one]
  | succ J ih=>
    intro μ
    rw [pow_succ' (2:ℕ) J,pow_mul,hu J μ]
    exact ih μ

lemma finePhase_power (n J : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,(u (k+1) μ)^2=u k μ) (χ : AddChar (Site 4 (scaleIndex n J)) ℂ) (μ : Fin 4) :
    ((u J μ)^2*χ (step μ))^(2^J)=(u 0 μ)^2*longRestrictChar n J χ (step μ) := by
  rw [mul_pow,chargedPhase_power u hu J μ,longRestrictChar_step]

def longRawSymbol (n : ℕ) (u : ℕ → Fin 4 → ℂ) :
    (J : ℕ) → AddChar (Site 4 (scaleIndex n J)) ℂ → Fin 4 → ℂ
  | 0,_,_=>1
  | J+1,χ,μ=>longRawSymbol n u J (restrictChar χ) μ*rawSymbol (fun ν=>(u (J+1) ν)^2) χ μ

/-- Exact all-depth actual zero-additive-noise transport. Each finest
character appears once, with the full raw filter and every scale factor. -/
theorem diagonalFlow_zero_long_alias (n : ℕ) (u : ℕ → Fin 4 → ℂ) :
    ∀j (D : AddChar (Site 4 (scaleIndex n (j+1))) ℂ → Fin 4 → ℂ)
      (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4),
      diagonalFlow n 0 u j D ψ μ=(1/16:ℂ)^(j+1)*
        ∑χ : LongFiber n (j+1) ψ,longRawSymbol n u (j+1) χ.val μ*D χ.val μ*
          star (longRawSymbol n u (j+1) χ.val μ) := by
  intro j
  induction j with
  | zero=>
    intro D ψ μ
    simp only [diagonalFlow,propagatorStep,Complex.ofReal_zero,inv_zero,zero_add,
      longRawSymbol,longRestrictChar,pow_one,one_mul]
    rfl
  | succ j ih=>
    intro D ψ μ
    change diagonalFlow n 0 u j (propagatorStep 0 (fun ν=>(u (j+2) ν)^2) D) ψ μ=_
    rw [ih]
    have hdistrib (ξ : LongFiber n (j+1) ψ) :
        longRawSymbol n u (j+1) ξ.val μ*
          propagatorStep 0 (fun ν=>(u (j+2) ν)^2) D ξ.val μ*
            star (longRawSymbol n u (j+1) ξ.val μ)=
        (1/16:ℂ)*∑χ : CharFiber (scaleIndex n (j+1)) ξ.val,
          longRawSymbol n u (j+2) χ.val μ*D χ.val μ*star (longRawSymbol n u (j+2) χ.val μ) := by
      have hq (χ : CharFiber (scaleIndex n (j+1)) ξ.val) :
          longRawSymbol n u (j+2) χ.val μ=longRawSymbol n u (j+1) ξ.val μ*
            rawSymbol (fun ν=>(u (j+2) ν)^2) χ.val μ := by
        change longRawSymbol n u (j+1) (restrictChar χ.val) μ*_=_
        rw [χ.property]
      simp_rw [hq]
      simp only [propagatorStep,Complex.ofReal_zero,inv_zero,zero_add,mul_sum,sum_mul,star_mul]
      apply sum_congr rfl
      intro χ _
      ring
    have hsum :
        (∑ξ : LongFiber n (j+1) ψ,∑χ : CharFiber (scaleIndex n (j+1)) ξ.val,
          longRawSymbol n u (j+2) χ.val μ*D χ.val μ*star (longRawSymbol n u (j+2) χ.val μ))=
        ∑χ : LongFiber n (j+2) ψ,longRawSymbol n u (j+2) χ.val μ*D χ.val μ*
          star (longRawSymbol n u (j+2) χ.val μ) := by
      have h:=Equiv.sum_comp (longFiberSuccEquiv n (j+1) ψ)
        (fun ξ=>longRawSymbol n u (j+2) ξ.2.val μ*D ξ.2.val μ*
          star (longRawSymbol n u (j+2) ξ.2.val μ))
      simpa only [Fintype.sum_sigma,longFiberSuccEquiv,Equiv.coe_fn_mk] using h.symm
    simp_rw [hdistrib]
    rw [←mul_sum,hsum,pow_succ (1/16:ℂ) (j+1)]
    ring

lemma finePhase_square (n J : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (χ : AddChar (Site 4 (scaleIndex n (J+1))) ℂ) (μ : Fin 4) :
    (u J μ)^2*restrictChar χ (step μ)=((u (J+1) μ)^2*χ (step μ))^2 := by
  rw [restrictChar_step,mul_pow,hu J μ]
  rfl

lemma rawSymbol_eq_cycleMean {n : ℕ} (ζ : Fin 4 → ℂ)
    (χ : AddChar (Site 4 (doubleIndex n)) ℂ) (μ : Fin 4) :
    rawSymbol ζ χ μ=2*(∏ν : Fin 4,cycleMean 2 (ζ ν*χ (step ν)))*
      cycleMean 2 (ζ μ*χ (step μ)) := by
  rw [rawSymbol_character_product]
  simp only [cycleMean_two,prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
  norm_num
  ring

/-- The full J-step raw filter is the actual geometric cell average times
its ordered path of length `2^J`, with no pointwise or spectral approximation. -/
theorem longRawSymbol_eq_cycleMean (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,(u (k+1) μ)^2=u k μ) :
    ∀J (χ : AddChar (Site 4 (scaleIndex n J)) ℂ) (μ : Fin 4),
      longRawSymbol n u J χ μ=(2:ℂ)^J*
        (∏ν : Fin 4,cycleMean (2^J) ((u J ν)^2*χ (step ν)))*
          cycleMean (2^J) ((u J μ)^2*χ (step μ)) := by
  intro J
  induction J with
  | zero=>
    intro χ μ
    simp only [longRawSymbol,pow_zero,cycleMean_one,prod_const_one,mul_one]
  | succ J ih=>
    intro χ μ
    letI : NeZero ((2:ℕ)^J):=⟨pow_ne_zero J (by decide)⟩
    rw [longRawSymbol,ih,rawSymbol_eq_cycleMean]
    simp_rw [finePhase_square n J u hu χ]
    simp only [pow_succ' (2:ℕ) J,cycleMean_double (2^J),prod_mul_distrib,pow_succ (2:ℂ) J]
    ring_nf <;> rfl

def longBaseChar (n J : ℕ) (ψ : AddChar (Site 4 n) ℂ) : LongFiber n J ψ:=
  Classical.choice (Fintype.card_pos_iff.mp (by rw [longFiber_card];positivity))

lemma characterRatio_power (n J : ℕ) (ψ : AddChar (Site 4 n) ℂ)
    (χ ξ : LongFiber n J ψ) (μ : Fin 4) :
    (χ.val (step μ)/ξ.val (step μ))^(2^J)=1 := by
  rw [div_pow,←longRestrictChar_step n J χ.val μ,←longRestrictChar_step n J ξ.val μ,
    χ.property,ξ.property]
  exact div_self (ψ.val_isUnit (step μ)).ne_zero

def phaseAliasMap (n J : ℕ) (ψ : AddChar (Site 4 n) ℂ) (χ : LongFiber n J ψ)
    (μ : Fin 4) : AddChar (ZMod (2^J)) ℂ:=by
  letI : NeZero ((2:ℕ)^J):=⟨pow_ne_zero J (by decide)⟩
  exact (characterRootEquiv (2^J)).symm
    ⟨χ.val (step μ)/(longBaseChar n J ψ).val (step μ),characterRatio_power n J ψ χ _ μ⟩

lemma phaseAliasMap_apply_one (n J : ℕ) (ψ : AddChar (Site 4 n) ℂ)
    (χ : LongFiber n J ψ) (μ : Fin 4) :
    phaseAliasMap n J ψ χ μ 1=χ.val (step μ)/(longBaseChar n J ψ).val (step μ) := by
  letI : NeZero ((2:ℕ)^J):=⟨pow_ne_zero J (by decide)⟩
  exact characterRootEquiv_symm_apply (2^J) _ _

lemma phaseAliasMap_injective (n J : ℕ) (ψ : AddChar (Site 4 n) ℂ) :
    Function.Injective (phaseAliasMap n J ψ) := by
  intro χ ξ h
  apply Subtype.ext
  apply char_ext_steps
  intro μ
  have he:=congrArg (fun f : Fin 4 → AddChar (ZMod (2^J)) ℂ=>f μ 1) h
  rw [phaseAliasMap_apply_one,phaseAliasMap_apply_one] at he
  exact (div_left_inj' ((longBaseChar n J ψ).val.val_isUnit (step μ)).ne_zero).mp he

lemma phaseAliasMap_card (n J : ℕ) (ψ : AddChar (Site 4 n) ℂ) :
    Fintype.card (LongFiber n J ψ)=Fintype.card (Fin 4 → AddChar (ZMod (2^J)) ℂ) := by
  letI : NeZero ((2:ℕ)^J):=⟨pow_ne_zero J (by decide)⟩
  rw [longFiber_card]
  simp only [Fintype.card_pi,AddChar.card_eq,ZMod.card,prod_const,card_univ,Fintype.card_fin]
  calc
    (16:ℕ)^J=((2:ℕ)^4)^J:=by norm_num
    _=(2:ℕ)^(4*J):=(pow_mul 2 4 J).symm
    _=(2:ℕ)^(J*4):=by rw [Nat.mul_comm 4 J]
    _=((2:ℕ)^J)^4:=pow_mul 2 J 4

/-- The actual finest-character fiber is exactly four independent cyclic
alias coordinates, with no choice of a momentum branch in the formula. -/
def phaseAliasEquiv (n J : ℕ) (ψ : AddChar (Site 4 n) ℂ) :
    LongFiber n J ψ ≃ (Fin 4 → AddChar (ZMod (2^J)) ℂ):=by
  letI : NeZero ((2:ℕ)^J):=⟨pow_ne_zero J (by decide)⟩
  exact Equiv.ofBijective (phaseAliasMap n J ψ)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨phaseAliasMap_injective n J ψ,phaseAliasMap_card n J ψ⟩)

lemma finePhase_eq_base_alias (n J : ℕ) (ψ : AddChar (Site 4 n) ℂ)
    (u : ℕ → Fin 4 → ℂ) (χ : LongFiber n J ψ) (μ : Fin 4) :
    (u J μ)^2*χ.val (step μ)=
      ((u J μ)^2*(longBaseChar n J ψ).val (step μ))*phaseAliasMap n J ψ χ μ 1 := by
  rw [phaseAliasMap_apply_one]
  field_simp [((longBaseChar n J ψ).val.val_isUnit (step μ)).ne_zero]


def baseFinePhase (n J : ℕ) (ψ : AddChar (Site 4 n) ℂ)
    (u : ℕ → Fin 4 → ℂ) (μ : Fin 4) : ℂ:=
  (u J μ)^2*(longBaseChar n J ψ).val (step μ)

lemma baseFinePhase_norm (n J : ℕ) (ψ : AddChar (Site 4 n) ℂ)
    (u : ℕ → Fin 4 → ℂ) (hunit : ∀k μ,‖u k μ‖=1) (μ : Fin 4) :
    ‖baseFinePhase n J ψ u μ‖=1 := by
  simp only [baseFinePhase,norm_mul,norm_pow,hunit,AddChar.norm_apply,one_pow,one_mul]

lemma baseFinePhase_power (n J : ℕ) (ψ : AddChar (Site 4 n) ℂ)
    (u : ℕ → Fin 4 → ℂ) (hu : ∀k μ,(u (k+1) μ)^2=u k μ) (μ : Fin 4) :
    (baseFinePhase n J ψ u μ)^(2^J)=(u 0 μ)^2*ψ (step μ) := by
  rw [baseFinePhase,finePhase_power n J u hu,(longBaseChar n J ψ).property]

lemma modeLaplacian_cycleSymbol {n : ℕ} (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,‖ζ μ‖=1) (χ : AddChar (Site 4 n) ℂ) :
    modeLaplacian ζ χ=∑μ : Fin 4,cycleSymbol (ζ μ*χ (step μ)) := by
  unfold modeLaplacian modeGradient
  apply sum_congr rfl
  intro μ _
  exact unit_gradient_square _ (by rw [norm_mul,hζ,AddChar.norm_apply,one_mul])

lemma longScale_coefficient (J : ℕ) :
    (1/16:ℂ)^J*((2:ℂ)^J)^2=(((2:ℕ)^J:ℂ)⁻¹)^2 := by
  have h : ((2:ℂ)^J)^2=(4:ℂ)^J := by
    rw [←pow_mul,Nat.mul_comm J 2,pow_mul]
    norm_num
  rw [h,←mul_pow]
  norm_num
  push_cast
  rw [h,←inv_pow]
  norm_num

/-- The actual full averaging filter, written as positive unit-phase alias
weights. Generic coarse components are assumed only to display the quotients. -/
lemma longRawSymbol_star_product (n J : ℕ) (ψ : AddChar (Site 4 n) ℂ)
    (u : ℕ → Fin 4 → ℂ) (hu : ∀k μ,(u (k+1) μ)^2=u k μ)
    (hunit : ∀k μ,‖u k μ‖=1)
    (hgeneric : ∀μ,1-(u 0 μ)^2*ψ (step μ)≠0)
    (χ : LongFiber n J ψ) (μ : Fin 4) :
    longRawSymbol n u J χ.val μ*star (longRawSymbol n u J χ.val μ)=
      ((2:ℂ)^J)^2*(∏ν : Fin 4,cycleAliasWeight (2^J) (baseFinePhase n J ψ u ν)
        (phaseAliasMap n J ψ χ ν))*
        cycleAliasWeight (2^J) (baseFinePhase n J ψ u μ) (phaseAliasMap n J ψ χ μ) := by
  letI : NeZero ((2:ℕ)^J):=⟨pow_ne_zero J (by decide)⟩
  have hw (ν : Fin 4) :
      cycleMean (2^J) ((u J ν)^2*χ.val (step ν))*
        star (cycleMean (2^J) ((u J ν)^2*χ.val (step ν)))=
      cycleAliasWeight (2^J) (baseFinePhase n J ψ u ν) (phaseAliasMap n J ψ χ ν) := by
    rw [finePhase_eq_base_alias]
    apply unit_cycleMean_aliasWeight
    · exact baseFinePhase_norm n J ψ u hunit ν
    · change 1-(baseFinePhase n J ψ u ν)^(2^J)≠0
      rw [baseFinePhase_power n J ψ u hu]
      exact hgeneric ν
  rw [longRawSymbol_eq_cycleMean n u hu J χ.val μ]
  simp only [star_mul,star_pow,star_ofNat,star_prod]
  calc
    _=((2:ℂ)^J)^2*
      ((∏ν : Fin 4,cycleMean (2^J) ((u J ν)^2*χ.val (step ν)))*
        (∏ν : Fin 4,star (cycleMean (2^J) ((u J ν)^2*χ.val (step ν)))))*
      (cycleMean (2^J) ((u J μ)^2*χ.val (step μ))*
        star (cycleMean (2^J) ((u J μ)^2*χ.val (step μ)))) := by ring
    _=_ := by rw [←prod_mul_distrib];simp_rw [hw]

/-- Full cyclic alias expression of the transported physical Maxwell data. -/
def cyclicBarePropagator (L : ℕ) [NeZero L] (z : Fin 4 → ℂ) (μ : Fin 4) : ℂ:=
  ((L:ℂ)⁻¹)^2*∑ξ : Fin 4 → AddChar (ZMod L) ℂ,
    (∏ν : Fin 4,cycleAliasWeight L (z ν) (ξ ν))*cycleAliasWeight L (z μ) (ξ μ)*
      (∑ν : Fin 4,cycleSymbol (z ν*ξ ν 1))⁻¹

/-- Exact finest-character dictionary for the actual repeated block applied
to the bare Maxwell propagator. It preserves all four averaging weights,
the ordered-path weight, every alias and the normalization. -/
theorem diagonalFlow_zero_bare_cyclic (n j : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,(u (k+1) μ)^2=u k μ) (hunit : ∀k μ,‖u k μ‖=1)
    (ψ : AddChar (Site 4 n) ℂ) (hgeneric : ∀μ,1-(u 0 μ)^2*ψ (step μ)≠0) (μ : Fin 4) :
    diagonalFlow n 0 u j (barePropagator (fun ν=>(u (j+1) ν)^2)) ψ μ=
      cyclicBarePropagator (2^(j+1)) (baseFinePhase n (j+1) ψ u) μ := by
  letI : NeZero ((2:ℕ)^(j+1)):=⟨pow_ne_zero (j+1) (by decide)⟩
  rw [diagonalFlow_zero_long_alias]
  have ht (χ : LongFiber n (j+1) ψ) :
      longRawSymbol n u (j+1) χ.val μ*
        barePropagator (fun ν=>(u (j+1) ν)^2) χ.val μ*
        star (longRawSymbol n u (j+1) χ.val μ)=
      ((2:ℂ)^(j+1))^2*
        ((∏ν : Fin 4,cycleAliasWeight (2^(j+1)) (baseFinePhase n (j+1) ψ u ν)
            (phaseAliasMap n (j+1) ψ χ ν))*
          cycleAliasWeight (2^(j+1)) (baseFinePhase n (j+1) ψ u μ)
            (phaseAliasMap n (j+1) ψ χ μ)*
          (∑ν : Fin 4,cycleSymbol (baseFinePhase n (j+1) ψ u ν*
            phaseAliasMap n (j+1) ψ χ ν 1))⁻¹) := by
    rw [mul_right_comm _ _ (star (longRawSymbol n u (j+1) χ.val μ)),
      longRawSymbol_star_product n (j+1) ψ u hu hunit hgeneric χ μ]
    rw [barePropagator,modeLaplacian_cycleSymbol _ (by intro ν;rw [norm_pow,hunit,one_pow])]
    have hph (ν : Fin 4) := finePhase_eq_base_alias n (j+1) ψ u χ ν
    simp_rw [hph]
    simp only [baseFinePhase]
    ring
  simp_rw [ht]
  rw [←mul_sum,←mul_assoc,longScale_coefficient]
  unfold cyclicBarePropagator
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  congr 1
  have h:=Equiv.sum_comp (phaseAliasEquiv n (j+1) ψ)
    (fun ξ : Fin 4 → AddChar (ZMod (2^(j+1))) ℂ=>
      (∏ν : Fin 4,cycleAliasWeight (2^(j+1)) (baseFinePhase n (j+1) ψ u ν) (ξ ν))*
        cycleAliasWeight (2^(j+1)) (baseFinePhase n (j+1) ψ u μ) (ξ μ)*
        (∑ν : Fin 4,cycleSymbol (baseFinePhase n (j+1) ψ u ν*ξ ν 1))⁻¹)
  exact h


lemma cyclic_sum_split (L : ℕ) [NeZero L]
    (f : (Fin 4 → AddChar (ZMod L) ℂ) → ℂ) :
    (∑ξ : Fin 4 → AddChar (ZMod L) ℂ,f ξ)=
      ∑σ : Fin 3 → AddChar (ZMod L) ℂ,∑χ : AddChar (ZMod L) ℂ,f (Fin.cons χ σ) := by
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 4=>AddChar (ZMod L) ℂ)) f,
    Fintype.sum_prod_type,sum_comm]
  rfl

def spatialAliasMass (L : ℕ) (z : Fin 4 → ℂ) (σ : Fin 3 → AddChar (ZMod L) ℂ) : ℂ:=
  ∑ν : Fin 3,cycleSymbol (z ν.succ*σ ν 1)

def spatialAliasWeight (L : ℕ) (z : Fin 4 → ℂ) (σ : Fin 3 → AddChar (ZMod L) ℂ) : ℂ:=
  ∏ν : Fin 3,cycleAliasWeight L (z ν.succ) (σ ν)

def timeResolvent (L : ℕ) [NeZero L] (z a : ℂ) : ℂ:=
  ∑χ : AddChar (ZMod L) ℂ,(a+cycleSymbol (z*χ 1))⁻¹

/-- Exact sum of the time aliases for each spatial component of the actual
four-dimensional all-depth filter. No spatial alias is discarded. -/
theorem cyclicBarePropagator_spatial (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : z 0≠0) (h1 : 1-(z 0)^L≠0)
    (ha : ∀σ : Fin 3 → AddChar (ZMod L) ℂ,spatialAliasMass L z σ≠0)
    (hden : ∀(σ : Fin 3 → AddChar (ZMod L) ℂ) (χ : AddChar (ZMod L) ℂ),
      spatialAliasMass L z σ+cycleSymbol (z 0*χ 1)≠0) (μ : Fin 3) :
    cyclicBarePropagator L z μ.succ=
      ((L:ℂ)⁻¹)^2*∑σ : Fin 3 → AddChar (ZMod L) ℂ,
        spatialAliasWeight L z σ*cycleAliasWeight L (z μ.succ) (σ μ)*
          ((spatialAliasMass L z σ)⁻¹-
            cycleSymbol ((z 0)^L)/(spatialAliasMass L z σ*(L:ℂ)^2)*
              timeResolvent L (z 0) (spatialAliasMass L z σ)) := by
  unfold cyclicBarePropagator
  rw [cyclic_sum_split]
  congr 1
  apply sum_congr rfl
  intro σ _
  simp only [Fin.prod_univ_succ,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  change (∑χ : AddChar (ZMod L) ℂ,
    (cycleAliasWeight L (z 0) χ*spatialAliasWeight L z σ)*cycleAliasWeight L (z μ.succ) (σ μ)*
      (cycleSymbol (z 0*χ 1)+spatialAliasMass L z σ)⁻¹)=_
  have ht:=weighted_character_resolvent_sum L (z 0) (spatialAliasMass L z σ) hz h1 (ha σ) (hden σ)
  calc
    _=spatialAliasWeight L z σ*cycleAliasWeight L (z μ.succ) (σ μ)*
        ∑χ : AddChar (ZMod L) ℂ,cycleAliasWeight L (z 0) χ*
          (spatialAliasMass L z σ+cycleSymbol (z 0*χ 1))⁻¹ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro χ _
      rw [add_comm (cycleSymbol (z 0*χ 1))]
      ring
    _=_ := by rw [ht];rfl

/-- The time-directed link carries the squared averaging weight. This
identity retains the complete first and second contact terms. -/
theorem cyclicBarePropagator_time (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : z 0≠0) (h1 : 1-(z 0)^L≠0)
    (ha : ∀σ : Fin 3 → AddChar (ZMod L) ℂ,spatialAliasMass L z σ≠0)
    (hden : ∀(σ : Fin 3 → AddChar (ZMod L) ℂ) (χ : AddChar (ZMod L) ℂ),
      spatialAliasMass L z σ+cycleSymbol (z 0*χ 1)≠0) :
    cyclicBarePropagator L z 0=
      ((L:ℂ)⁻¹)^2*∑σ : Fin 3 → AddChar (ZMod L) ℂ,
        spatialAliasWeight L z σ*
          ((spatialAliasMass L z σ)⁻¹-
            cycleSymbol ((z 0)^L)*(((L:ℂ)^2-1)/(6*spatialAliasMass L z σ*(L:ℂ)^2)+
              1/((spatialAliasMass L z σ)^2*(L:ℂ)^2))+
            (cycleSymbol ((z 0)^L))^2/((spatialAliasMass L z σ)^2*(L:ℂ)^4)*
              timeResolvent L (z 0) (spatialAliasMass L z σ)) := by
  unfold cyclicBarePropagator
  rw [cyclic_sum_split]
  congr 1
  apply sum_congr rfl
  intro σ _
  simp only [Fin.prod_univ_succ,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  change (∑χ : AddChar (ZMod L) ℂ,
    (cycleAliasWeight L (z 0) χ*spatialAliasWeight L z σ)*cycleAliasWeight L (z 0) χ*
      (cycleSymbol (z 0*χ 1)+spatialAliasMass L z σ)⁻¹)=_
  have ht:=square_weighted_character_resolvent_sum L (z 0) (spatialAliasMass L z σ) hz h1 (ha σ) (hden σ)
  calc
    _=spatialAliasWeight L z σ*
        ∑χ : AddChar (ZMod L) ℂ,(cycleAliasWeight L (z 0) χ)^2*
          (spatialAliasMass L z σ+cycleSymbol (z 0*χ 1))⁻¹ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro χ _
      rw [add_comm (cycleSymbol (z 0*χ 1))]
      ring
    _=_ := by rw [ht];rfl


def spatialAliasMassReal (L : ℕ) (z : Fin 4 → ℂ) (σ : Fin 3 → AddChar (ZMod L) ℂ) : ℝ:=
  ∑ν : Fin 3,‖z ν.succ*σ ν 1-1‖^2

lemma spatialAliasMass_eq_real (L : ℕ) [NeZero L] (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1)
    (σ : Fin 3 → AddChar (ZMod L) ℂ) :
    spatialAliasMass L z σ=(spatialAliasMassReal L z σ:ℂ) := by
  unfold spatialAliasMass spatialAliasMassReal
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro ν _
  exact unit_cycleSymbol_eq_norm _ (by rw [norm_mul,hz,AddChar.norm_apply,one_mul])

lemma spatialAliasMassReal_pos (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hgeneric : ∀μ,1-(z μ)^L≠0) (σ : Fin 3 → AddChar (ZMod L) ℂ) :
    0<spatialAliasMassReal L z σ := by
  apply sum_pos' (fun ν _=>sq_nonneg _)
  refine ⟨0,mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr ?_)⟩
  intro he
  have hq:=one_sub_mul_char_ne_zero L (z (Fin.succ (0:Fin 3))) (hgeneric _) (σ 0)
  exact hq (by rw [sub_eq_zero.mp he,sub_self])

lemma spatialAliasMass_ne_zero (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0)
    (σ : Fin 3 → AddChar (ZMod L) ℂ) : spatialAliasMass L z σ≠0 := by
  rw [spatialAliasMass_eq_real L z hz σ]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (spatialAliasMassReal_pos L z hgeneric σ))

lemma time_mass_den_ne_zero (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0)
    (σ : Fin 3 → AddChar (ZMod L) ℂ) (χ : AddChar (ZMod L) ℂ) :
    spatialAliasMass L z σ+cycleSymbol (z 0*χ 1)≠0 := by
  rw [spatialAliasMass_eq_real L z hz σ,
    unit_cycleSymbol_eq_norm _ (by rw [norm_mul,hz,AddChar.norm_apply,one_mul]),←Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (add_pos_of_pos_of_nonneg
    (spatialAliasMassReal_pos L z hgeneric σ) (sq_nonneg _)))

/-- The time sum in the actual four-dimensional map is an explicit pole,
with positive real mass fixed by the complete spatial alias. -/
theorem timeResolvent_pole (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0)
    (σ : Fin 3 → AddChar (ZMod L) ℂ) :
    timeResolvent L (z 0) (spatialAliasMass L z σ)=
      (L:ℂ)*cyclePoleAmplitude L (massRadius (spatialAliasMassReal L z σ))/
        (2*(cyclePole L (massRadius (spatialAliasMassReal L z σ))-cycleCos ((z 0)^L))) := by
  rw [spatialAliasMass_eq_real L z hz σ]
  exact real_massive_character_resolvent_pole L _ (z 0)
    (spatialAliasMassReal_pos L z hgeneric σ) (hz 0)


def aliasPole (L : ℕ) (z : Fin 4 → ℂ) (σ : Fin 3 → AddChar (ZMod L) ℂ) : ℂ:=
  cyclePole L (massRadius (spatialAliasMassReal L z σ))

def aliasAmplitude (L : ℕ) (z : Fin 4 → ℂ) (σ : Fin 3 → AddChar (ZMod L) ℂ) : ℂ:=
  cyclePoleAmplitude L (massRadius (spatialAliasMassReal L z σ))

def aliasResidueScale (L : ℕ) (z : Fin 4 → ℂ) (σ : Fin 3 → AddChar (ZMod L) ℂ) : ℂ:=
  spatialAliasWeight L z σ*aliasAmplitude L z σ*(aliasPole L z σ-1)/
    ((spatialAliasMass L z σ)^2*(L:ℂ)^5)

def aliasDiagonalConstant (L : ℕ) (z : Fin 4 → ℂ)
    (σ : Fin 3 → AddChar (ZMod L) ℂ) (μ : Fin 3) : ℂ:=
  spatialAliasWeight L z σ*cycleAliasWeight L (z μ.succ) (σ μ)*
    ((spatialAliasMass L z σ)⁻¹-aliasAmplitude L z σ/(spatialAliasMass L z σ*(L:ℂ)))/(L:ℂ)^2

def aliasRankConstant (L : ℕ) (z : Fin 4 → ℂ) (σ : Fin 3 → AddChar (ZMod L) ℂ) : ℂ:=
  spatialAliasWeight L z σ*(-((L:ℂ)^2-1)/(6*spatialAliasMass L z σ*(L:ℂ)^4)-
    1/((spatialAliasMass L z σ)^2*(L:ℂ)^4)+
    aliasAmplitude L z σ/((spatialAliasMass L z σ)^2*(L:ℂ)^5))

def aliasCenterResidue (L : ℕ) (z : Fin 4 → ℂ) (σ : Fin 3 → AddChar (ZMod L) ℂ) : ℂ:=
  spatialAliasWeight L z σ/(2*spatialAliasMass L z σ*(L:ℂ)^2)

lemma aliasPole_den_pos (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0)
    (σ : Fin 3 → AddChar (ZMod L) ℂ) :
    0<aliasPole L z σ-cycleCos ((z 0)^L) :=
  unit_mass_pole_den_pos L _ (z 0) (spatialAliasMassReal_pos L z hgeneric σ) (hz 0)

lemma spatialFineSymbol_ne_zero (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0)
    (σ : Fin 3 → AddChar (ZMod L) ℂ) (μ : Fin 3) :
    cycleSymbol (z μ.succ*σ μ 1)≠0 :=
  cycleSymbol_ne_zero _ (mul_ne_zero (unit_phase_ne_zero (hz _)) ((σ μ).val_isUnit 1).ne_zero)
    (one_sub_mul_char_ne_zero L (z μ.succ) (hgeneric _) (σ μ))

/-- Actual spatial propagators decomposed into their constant term and all
massive alias residues. This identity supplies the diagonal part of the
conditional matrix Stieltjes representation. -/
theorem cyclicBarePropagator_spatial_residues (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0) (μ : Fin 3) :
    cyclicBarePropagator L z μ.succ=
      ∑σ : Fin 3 → AddChar (ZMod L) ℂ,
        (aliasDiagonalConstant L z σ μ+
          aliasResidueScale L z σ/(aliasPole L z σ-cycleCos ((z 0)^L))*
            (spatialAliasMass L z σ*cycleSymbol ((z μ.succ)^L)/cycleSymbol (z μ.succ*σ μ 1))) := by
  rw [cyclicBarePropagator_spatial L z (unit_phase_ne_zero (hz 0)) (hgeneric 0)
    (spatialAliasMass_ne_zero L z hz hgeneric) (time_mass_den_ne_zero L z hz hgeneric)]
  simp_rw [timeResolvent_pole L z hz hgeneric]
  rw [mul_sum]
  apply sum_congr rfl
  intro σ _
  rw [cycleSymbol_eq_cos ((z 0)^L)]
  have hsplit:=spatial_resolvent_split (L:ℂ) (spatialAliasWeight L z σ)
    (cycleSymbol ((z μ.succ)^L)) (cycleSymbol (z μ.succ*σ μ 1))
    (spatialAliasMass L z σ) (aliasAmplitude L z σ) (aliasPole L z σ) (cycleCos ((z 0)^L))
    (Nat.cast_ne_zero.mpr (NeZero.ne L)) (spatialFineSymbol_ne_zero L z hz hgeneric σ μ)
    (spatialAliasMass_ne_zero L z hz hgeneric σ) (ne_of_gt (aliasPole_den_pos L z hz hgeneric σ))
  convert! hsplit using 1 <;>
    simp only [aliasDiagonalConstant,aliasResidueScale,aliasAmplitude,aliasPole,cycleAliasWeight] <;> ring

/-- The time component divided by its coarse Maxwell symbol has the exact
center pole, constant term and negative rank-one part of each massive residue. -/
theorem cyclicBarePropagator_time_residues (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0) :
    cyclicBarePropagator L z 0/cycleSymbol ((z 0)^L)=
      ∑σ : Fin 3 → AddChar (ZMod L) ℂ,
        (aliasCenterResidue L z σ/(1-cycleCos ((z 0)^L))+aliasRankConstant L z σ-
          aliasResidueScale L z σ/(aliasPole L z σ-cycleCos ((z 0)^L))) := by
  rw [cyclicBarePropagator_time L z (unit_phase_ne_zero (hz 0)) (hgeneric 0)
    (spatialAliasMass_ne_zero L z hz hgeneric) (time_mass_den_ne_zero L z hz hgeneric)]
  simp_rw [timeResolvent_pole L z hz hgeneric]
  rw [mul_sum,sum_div]
  apply sum_congr rfl
  intro σ _
  rw [cycleSymbol_eq_cos ((z 0)^L)]
  have hX : 1-cycleCos ((z 0)^L)≠0 := by
    have hLap:=cycleSymbol_ne_zero ((z 0)^L) (pow_ne_zero L (unit_phase_ne_zero (hz 0))) (hgeneric 0)
    rw [cycleSymbol_eq_cos] at hLap
    exact fun h=>hLap (by rw [h,mul_zero])
  have hsplit:=time_resolvent_split (L:ℂ) (spatialAliasWeight L z σ)
    (spatialAliasMass L z σ) (aliasAmplitude L z σ) (aliasPole L z σ) (cycleCos ((z 0)^L))
    (Nat.cast_ne_zero.mpr (NeZero.ne L)) (spatialAliasMass_ne_zero L z hz hgeneric σ) hX
    (ne_of_gt (aliasPole_den_pos L z hz hgeneric σ))
  convert! hsplit using 1 <;>
    simp only [aliasCenterResidue,aliasRankConstant,aliasResidueScale,aliasAmplitude,aliasPole] <;> ring


lemma spatialAliasWeight_pos (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0)
    (σ : Fin 3 → AddChar (ZMod L) ℂ) : 0<spatialAliasWeight L z σ :=
  prod_pos (fun ν _=>cycleAliasWeight_pos L _ (hz _) (hgeneric _) (σ ν))

lemma aliasResidueScale_pos (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0)
    (σ : Fin 3 → AddChar (ZMod L) ℂ) : 0<aliasResidueScale L z σ := by
  have hL : (0:ℂ)<L:=by exact_mod_cast (NeZero.pos L)
  have ha:=spatialAliasMassReal_pos L z hgeneric σ
  have hmass : 0<spatialAliasMass L z σ:=by
    rw [spatialAliasMass_eq_real L z hz σ]
    exact Complex.zero_lt_real.mpr ha
  exact div_pos (mul_pos (mul_pos (spatialAliasWeight_pos L z hz hgeneric σ)
    (cyclePoleAmplitude_pos L _ (massRadius_pos _ ha) (massRadius_lt_one _ ha)))
    (sub_pos.mpr (cyclePole_gt_one L _ (massRadius_pos _ ha) (massRadius_lt_one _ ha))))
    (mul_pos (pow_pos hmass 2) (pow_pos hL 5))

def cyclicPropagator (L : ℕ) [NeZero L] (α A B : ℝ) (z : Fin 4 → ℂ) (μ : Fin 4) : ℂ:=
  ((A:ℂ)+(B:ℂ)*cycleCos ((z μ)^L))/(α:ℂ)+cyclicBarePropagator L z μ

/-- Complete actual propagator: the cyclic fine Maxwell expression plus
exact accumulated kernel noise, with the original alpha convention. -/
theorem diagonalFlow_bare_cyclic (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,(u (k+1) μ)^2=u k μ) (hunit : ∀k μ,‖u k μ‖=1)
    (ψ : AddChar (Site 4 n) ℂ) (hgeneric : ∀μ,1-(u 0 μ)^2*ψ (step μ)≠0) (μ : Fin 4) :
    diagonalFlow n α u j (barePropagator (fun ν=>(u (j+1) ν)^2)) ψ μ=
      cyclicPropagator (2^(j+1)) α (noiseA (j+1)) (noiseB (j+1))
        (baseFinePhase n (j+1) ψ u) μ := by
  rw [diagonalFlow_noise_decomposition n α u hunit hu]
  simp only [Pi.add_apply]
  rw [diagonalFlow_zero_bare_cyclic n j u hu hunit ψ hgeneric μ]
  unfold cyclicPropagator
  rw [baseFinePhase_power n (j+1) ψ u hu]
  congr 1
  have hp : ‖(u 0 μ)^2*ψ (step μ)‖=1:=by
    rw [norm_mul,norm_pow,hunit,one_pow,AddChar.norm_apply,one_mul]
  rw [noiseProfile,affineProfile,phaseCos_eq_re,unit_cycleCos_eq_re _ hp]
  ring

def massGramRows (a0 a1 a2 b c : ℝ) : Matrix (Fin 2) (Fin 3) ℝ:=
  !![b,-b⁻¹,-b⁻¹;0,c,-(a0+a1+a2)/((a1+a2)*c)]

lemma massGramRows_gram (a0 a1 a2 b c : ℝ)
    (h0 : a0≠0) (h1 : a1≠0) (h2 : a2≠0) (hS : a1+a2≠0)
    (hA : a0+a1+a2≠0) (hb0 : b≠0) (hc0 : c≠0)
    (hb : b^2=(a1+a2)/a0) (hc : c^2=(a0+a1+a2)*a2/(a1*(a1+a2))) :
    (massGramRows a0 a1 a2 b c).transpose*massGramRows a0 a1 a2 b c=
      Matrix.diagonal ![(a0+a1+a2)/a0,(a0+a1+a2)/a1,(a0+a1+a2)/a2]-(Matrix.of fun (_ : Fin 3) (_ : Fin 3)=>(1:ℝ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [massGramRows,Matrix.mul_apply,Matrix.transpose_apply,Matrix.sub_apply,
      Matrix.diagonal_apply,Matrix.of_apply,Fin.sum_univ_two,hb0,hc0] <;>
    simp only [←pow_two,div_pow,mul_pow,inv_pow,hb,hc] <;>
    field_simp [h0,h1,h2,hS,hA,hb0,hc0] <;> ring


def spatialGradient (L : ℕ) (z : Fin 4 → ℂ) (μ : Fin 3) : ℂ:=(z μ.succ)^L-1

def spatialRankOne (L : ℕ) (z : Fin 4 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ:=
  Matrix.vecMulVec (spatialGradient L z) (star (spatialGradient L z))

def aliasResidueMatrix (L : ℕ) (z : Fin 4 → ℂ)
    (σ : Fin 3 → AddChar (ZMod L) ℂ) : Matrix (Fin 3) (Fin 3) ℂ:=
  Matrix.diagonal (fun μ=>spatialAliasMass L z σ*cycleSymbol ((z μ.succ)^L)/
    cycleSymbol (z μ.succ*σ μ 1))-spatialRankOne L z

def bareTemporalMatrix (L : ℕ) [NeZero L] (z : Fin 4 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ:=
  Matrix.diagonal (fun μ=>cyclicBarePropagator L z μ.succ)+
    (cyclicBarePropagator L z 0/cycleSymbol ((z 0)^L)) • spatialRankOne L z

def bareStieltjesConstant (L : ℕ) [NeZero L] (z : Fin 4 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ:=
  Matrix.diagonal (fun μ=>∑σ : Fin 3 → AddChar (ZMod L) ℂ,aliasDiagonalConstant L z σ μ)+
    (∑σ : Fin 3 → AddChar (ZMod L) ℂ,aliasRankConstant L z σ) • spatialRankOne L z

/-- Exact matrix Stieltjes representation of the complete transported bare
Maxwell data, with the center pole and every spatial-alias matrix explicit. -/
theorem bareTemporalMatrix_stieltjes (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0) :
    bareTemporalMatrix L z=bareStieltjesConstant L z+
      ((∑σ : Fin 3 → AddChar (ZMod L) ℂ,aliasCenterResidue L z σ)/(1-cycleCos ((z 0)^L))) •
        spatialRankOne L z+
      ∑σ : Fin 3 → AddChar (ZMod L) ℂ,
        (aliasResidueScale L z σ/(aliasPole L z σ-cycleCos ((z 0)^L))) • aliasResidueMatrix L z σ := by
  ext i j
  simp only [bareTemporalMatrix,bareStieltjesConstant,aliasResidueMatrix,
    Matrix.add_apply,Matrix.diagonal_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.sum_apply,Matrix.sub_apply]
  rw [cyclicBarePropagator_time_residues L z hz hgeneric]
  by_cases hij : i=j
  · subst j
    simp only [ite_true]
    rw [cyclicBarePropagator_spatial_residues L z hz hgeneric]
    simp only [sum_add_distrib,sum_sub_distrib,mul_add,add_mul,mul_sub,sub_mul,
      div_eq_mul_inv,←sum_mul,←mul_sum]
    ring
  · simp only [if_neg hij]
    simp only [sum_add_distrib,sum_sub_distrib,mul_add,add_mul,mul_sub,sub_mul,
      div_eq_mul_inv,←sum_mul,←mul_sum]
    ring

def gaugeSliceMatrix (d D : Fin 4 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ:=
  Matrix.diagonal (fun μ=>D μ.succ)+
    (D 0/(star (d 0)*d 0)) •
      Matrix.vecMulVec (fun μ : Fin 3=>d μ.succ) (star (fun μ : Fin 3=>d μ.succ))

lemma modeDetFactor_fin4 (d D : Fin 4 → ℂ) :
    modeDetFactor d D=
      star (d 0)*d 0*D 1*D 2*D 3+star (d 1)*d 1*D 0*D 2*D 3+
      star (d 2)*d 2*D 0*D 1*D 3+star (d 3)*d 3*D 0*D 1*D 2 := by
  have hu : (univ : Finset (Fin 4))={0,1,2,3}:=by decide
  unfold modeDetFactor
  rw [Fin.sum_univ_four]
  have h0 : univ.erase (0:Fin 4)={1,2,3}:=by decide
  have h1 : univ.erase (1:Fin 4)={0,2,3}:=by decide
  have h2 : univ.erase (2:Fin 4)={0,1,3}:=by decide
  have h3 : univ.erase (3:Fin 4)={0,1,2}:=by decide
  simp only [h0,h1,h2,h3]
  norm_num [Fin.ext_iff]
  ring

/-- The slice determinant is exactly the existing complete four-component
scalar gauge factor. No propagator component is divided out. -/
theorem gaugeSliceMatrix_det (d D : Fin 4 → ℂ) (h0 : star (d 0)*d 0≠0) :
    (star (d 0)*d 0)*(gaugeSliceMatrix d D).det=modeDetFactor d D := by
  have hd : d 0≠0:=fun h=>h0 (by rw [h,mul_zero])
  have hs : star (d 0)≠0:=star_ne_zero.mpr hd
  rw [Matrix.det_fin_three,modeDetFactor_fin4]
  simp only [gaugeSliceMatrix,Matrix.add_apply,Matrix.diagonal_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,Pi.star_apply]
  norm_num [Fin.ext_iff]
  have he : Fin.succ (2:Fin 3)=(3:Fin 4):=by decide
  simp only [he]
  field_simp [h0,hd,hs]
  ring


def spatialMassRows (a : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 3) ℝ:=
  massGramRows (a 0) (a 1) (a 2)
    (Real.sqrt ((a 1+a 2)/a 0))
    (Real.sqrt ((a 0+a 1+a 2)*a 2/(a 1*(a 1+a 2))))

lemma spatialMassRows_gram (a : Fin 3 → ℝ) (ha : ∀μ,0<a μ) :
    (spatialMassRows a).transpose*spatialMassRows a=
      Matrix.diagonal (fun μ=>(∑ν : Fin 3,a ν)/a μ)-
        (Matrix.of fun (_ : Fin 3) (_ : Fin 3)=>(1:ℝ)) := by
  have hS : 0<a 1+a 2:=add_pos (ha 1) (ha 2)
  have hA : 0<a 0+a 1+a 2:=add_pos (add_pos (ha 0) (ha 1)) (ha 2)
  have hb : 0<(a 1+a 2)/a 0:=div_pos hS (ha 0)
  have hc : 0<(a 0+a 1+a 2)*a 2/(a 1*(a 1+a 2)):=
    div_pos (mul_pos hA (ha 2)) (mul_pos (ha 1) hS)
  have h:=massGramRows_gram (a 0) (a 1) (a 2) _ _
    (ne_of_gt (ha 0)) (ne_of_gt (ha 1)) (ne_of_gt (ha 2))
    (ne_of_gt hS) (ne_of_gt hA) (ne_of_gt (Real.sqrt_pos.mpr hb)) (ne_of_gt (Real.sqrt_pos.mpr hc))
    (Real.sq_sqrt hb.le) (Real.sq_sqrt hc.le)
  convert! h using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]

def spatialMaxwellRows (a : Fin 3 → ℝ) (v : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 3) ℂ:=
  (spatialMassRows a).map Complex.ofReal*Matrix.diagonal (star v)

def weightedMaxwellResidue (a : Fin 3 → ℝ) (v : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ:=
  Matrix.diagonal (fun μ=>(((∑ν : Fin 3,a ν)/a μ:ℝ):ℂ)*star (v μ)*v μ)-
    Matrix.vecMulVec v (star v)

/-- Every positive three-component mass produces the displayed two-row
Gram factor. Complex phases of the coarse gradient remain explicit. -/
theorem spatialMaxwellRows_gram (a : Fin 3 → ℝ) (ha : ∀μ,0<a μ) (v : Fin 3 → ℂ) :
    (spatialMaxwellRows a v)ᴴ*spatialMaxwellRows a v=weightedMaxwellResidue a v := by
  let K:=(spatialMassRows a).map Complex.ofReal
  have hK : Kᴴ*K=(Matrix.diagonal (fun μ=>(∑ν : Fin 3,a ν)/a μ)-
      (Matrix.of fun (_ : Fin 3) (_ : Fin 3)=>(1:ℝ))).map Complex.ofReal := by
    ext i j
    simp only [K,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.map_apply,
      Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_mul,←Complex.ofReal_sum]
    exact congrArg Complex.ofReal (congrFun (congrFun (spatialMassRows_gram a ha) i) j)
  change (K*Matrix.diagonal (star v))ᴴ*(K*Matrix.diagonal (star v))=_
  have hD : (Matrix.diagonal (star v))ᴴ=Matrix.diagonal v := by
    simp only [Matrix.diagonal_conjTranspose,star_star]
  rw [Matrix.conjTranspose_mul,hD,Matrix.mul_assoc,←Matrix.mul_assoc Kᴴ K _,hK]
  ext i j
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.map_apply,Matrix.sub_apply,
    Matrix.diagonal_apply,weightedMaxwellResidue,Matrix.vecMulVec_apply,Pi.star_apply,
    Matrix.of_apply,Complex.ofReal_sub,Complex.ofReal_one]
  split_ifs <;> simp_all <;> ring

lemma weightedMaxwellResidue_posSemidef (a : Fin 3 → ℝ) (ha : ∀μ,0<a μ) (v : Fin 3 → ℂ) :
    (weightedMaxwellResidue a v).PosSemidef := by
  rw [←spatialMaxwellRows_gram a ha v]
  exact Matrix.posSemidef_conjTranspose_mul_self _


def spatialMassVector (L : ℕ) (z : Fin 4 → ℂ) (σ : Fin 3 → AddChar (ZMod L) ℂ) (μ : Fin 3) : ℝ:=
  ‖z μ.succ*σ μ 1-1‖^2

lemma spatialMassVector_pos (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hgeneric : ∀μ,1-(z μ)^L≠0) (σ : Fin 3 → AddChar (ZMod L) ℂ) (μ : Fin 3) :
    0<spatialMassVector L z σ μ := by
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro he
  have hq:=one_sub_mul_char_ne_zero L (z μ.succ) (hgeneric _) (σ μ)
  exact hq (by rw [sub_eq_zero.mp he,sub_self])

lemma aliasResidueMatrix_eq_weightedMaxwell (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (σ : Fin 3 → AddChar (ZMod L) ℂ) :
    aliasResidueMatrix L z σ=weightedMaxwellResidue (spatialMassVector L z σ) (spatialGradient L z) := by
  have hd : (fun μ : Fin 3=>spatialAliasMass L z σ*cycleSymbol ((z μ.succ)^L)/
      cycleSymbol (z μ.succ*σ μ 1))=
      (fun μ : Fin 3=>(((∑ν : Fin 3,spatialMassVector L z σ ν)/spatialMassVector L z σ μ:ℝ):ℂ)*
        star (spatialGradient L z μ)*spatialGradient L z μ) := by
    funext μ
    rw [spatialAliasMass_eq_real L z hz σ,
      unit_cycleSymbol_eq_norm (z μ.succ*σ μ 1) (by rw [norm_mul,hz,AddChar.norm_apply,one_mul]),
      ←unit_gradient_square ((z μ.succ)^L) (by rw [norm_pow,hz,one_pow])]
    simp only [spatialMassVector,spatialAliasMassReal,spatialGradient,Complex.ofReal_div,
      Complex.ofReal_sum]
    ring
  simp only [aliasResidueMatrix,weightedMaxwellResidue,hd,spatialRankOne]

/-- The actual matrix residue has a proved two-row Gram factor; positivity
and rank at most two are consequences of this explicit identity. -/
theorem aliasResidueMatrix_gram (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0)
    (σ : Fin 3 → AddChar (ZMod L) ℂ) :
    (spatialMaxwellRows (spatialMassVector L z σ) (spatialGradient L z))ᴴ*
      spatialMaxwellRows (spatialMassVector L z σ) (spatialGradient L z)=aliasResidueMatrix L z σ := by
  rw [aliasResidueMatrix_eq_weightedMaxwell L z hz σ]
  exact spatialMaxwellRows_gram _ (spatialMassVector_pos L z hgeneric σ) _

lemma aliasResidueMatrix_posSemidef (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0)
    (σ : Fin 3 → AddChar (ZMod L) ℂ) : (aliasResidueMatrix L z σ).PosSemidef := by
  rw [←aliasResidueMatrix_gram L z hz hgeneric σ]
  exact Matrix.posSemidef_conjTranspose_mul_self _

def cyclicTemporalMatrix (L : ℕ) [NeZero L] (α A B : ℝ) (z : Fin 4 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ:=
  Matrix.diagonal (fun μ=>cyclicPropagator L α A B z μ.succ)+
    (cyclicPropagator L α A B z 0/cycleSymbol ((z 0)^L)) • spatialRankOne L z

def temporalStieltjesConstant (L : ℕ) [NeZero L] (α A B : ℝ) (z : Fin 4 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ:=
  bareStieltjesConstant L z+
    Matrix.diagonal (fun μ=>((A:ℂ)+(B:ℂ)*cycleCos ((z μ.succ)^L))/(α:ℂ))-
    ((B:ℂ)/(2*(α:ℂ))) • spatialRankOne L z

def temporalCenterResidue (L : ℕ) [NeZero L] (α A B : ℝ) (z : Fin 4 → ℂ) : ℂ:=
  ((A:ℂ)+(B:ℂ))/(2*(α:ℂ))+∑σ : Fin 3 → AddChar (ZMod L) ℂ,aliasCenterResidue L z σ

lemma noise_time_resolvent_split (α A B : ℝ) (X : ℂ) (hα : α≠0) (hX : 1-X≠0) :
    (((A:ℂ)+(B:ℂ)*X)/(α:ℂ))/(2*(1-X))=
      (((A:ℂ)+(B:ℂ))/(2*(α:ℂ)))/(1-X)-(B:ℂ)/(2*(α:ℂ)) := by
  field_simp [Complex.ofReal_ne_zero.mpr hα,hX]
  ring

/-- Complete actual diagonal propagator matrix, including kernel noise,
written with its explicit constant, center pole and positive massive residues. -/
theorem cyclicTemporalMatrix_stieltjes (L : ℕ) [NeZero L] (α A B : ℝ) (hα : α≠0)
    (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0) :
    cyclicTemporalMatrix L α A B z=temporalStieltjesConstant L α A B z+
      (temporalCenterResidue L α A B z/(1-cycleCos ((z 0)^L))) • spatialRankOne L z+
      ∑σ : Fin 3 → AddChar (ZMod L) ℂ,
        (aliasResidueScale L z σ/(aliasPole L z σ-cycleCos ((z 0)^L))) • aliasResidueMatrix L z σ := by
  have hsplit : cyclicTemporalMatrix L α A B z=bareTemporalMatrix L z+
      Matrix.diagonal (fun μ=>((A:ℂ)+(B:ℂ)*cycleCos ((z μ.succ)^L))/(α:ℂ))+
      ((((A:ℂ)+(B:ℂ)*cycleCos ((z 0)^L))/(α:ℂ))/cycleSymbol ((z 0)^L)) • spatialRankOne L z := by
    ext i j
    simp only [cyclicTemporalMatrix,bareTemporalMatrix,cyclicPropagator,Matrix.add_apply,
      Matrix.diagonal_apply,Matrix.smul_apply,smul_eq_mul]
    split_ifs <;> ring
  have hX : 1-cycleCos ((z 0)^L)≠0 := by
    have hLap:=cycleSymbol_ne_zero ((z 0)^L) (pow_ne_zero L (unit_phase_ne_zero (hz 0))) (hgeneric 0)
    rw [cycleSymbol_eq_cos] at hLap
    exact fun h=>hLap (by rw [h,mul_zero])
  rw [hsplit,bareTemporalMatrix_stieltjes L z hz hgeneric,
    cycleSymbol_eq_cos ((z 0)^L),noise_time_resolvent_split α A B _ hα hX]
  ext i j
  simp only [temporalStieltjesConstant,temporalCenterResidue,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv]
  ring

/-- The complete temporal matrix preserves the original scalar gauge factor.
The coarse time-gradient norm is the sole explicitly divided quantity. -/
theorem cyclicTemporalMatrix_det (L : ℕ) [NeZero L] (α A B : ℝ) (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0) :
    cycleSymbol ((z 0)^L)*(cyclicTemporalMatrix L α A B z).det=
      modeDetFactor (fun μ=>(z μ)^L-1) (cyclicPropagator L α A B z) := by
  have hs : star ((z 0)^L-1)*((z 0)^L-1)=cycleSymbol ((z 0)^L):=
    unit_gradient_square _ (by rw [norm_pow,hz,one_pow])
  have h0 : cycleSymbol ((z 0)^L)≠0:=
    cycleSymbol_ne_zero _ (pow_ne_zero L (unit_phase_ne_zero (hz 0))) (hgeneric 0)
  have h:=gaugeSliceMatrix_det (fun μ=>(z μ)^L-1) (cyclicPropagator L α A B z) (by simpa only [hs] using h0)
  have hg : spatialGradient L z=(fun μ : Fin 3=>(z μ.succ)^L-1):=rfl
  simpa only [gaugeSliceMatrix,cyclicTemporalMatrix,hs,spatialRankOne,hg] using h


lemma aliasCenterResidue_pos (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0)
    (σ : Fin 3 → AddChar (ZMod L) ℂ) : 0<aliasCenterResidue L z σ := by
  have hL : (0:ℂ)<L:=by exact_mod_cast (NeZero.pos L)
  have ha : 0<spatialAliasMass L z σ:=by
    rw [spatialAliasMass_eq_real L z hz σ]
    exact Complex.zero_lt_real.mpr (spatialAliasMassReal_pos L z hgeneric σ)
  exact div_pos (spatialAliasWeight_pos L z hz hgeneric σ)
    (mul_pos (mul_pos (by norm_num : (0:ℂ)<2) ha) (pow_pos hL 2))

lemma temporalCenterResidue_pos (L : ℕ) [NeZero L] (α A B : ℝ) (hα : 0<α) (hAB : 0≤A+B)
    (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0) :
    0<temporalCenterResidue L α A B z := by
  have hn : (0:ℂ)≤((A:ℂ)+(B:ℂ))/(2*(α:ℂ)):=
    div_nonneg (by exact_mod_cast hAB) (mul_nonneg (by norm_num) (Complex.zero_le_real.mpr hα.le))
  exact add_pos_of_nonneg_of_pos hn
    (sum_pos (fun σ _=>aliasCenterResidue_pos L z hz hgeneric σ) univ_nonempty)

lemma nonnegative_complex_sqrt_square (r : ℂ) (hr : 0≤r) : (Real.sqrt r.re:ℂ)^2=r := by
  have he : r=(r.re:ℂ):=Complex.eq_re_of_ofReal_le hr
  rw [←Complex.ofReal_pow,Real.sq_sqrt (Complex.nonneg_iff.mp hr).1,←he]

lemma sqrt_smul_gram {m n : Type*} [Fintype m] (r : ℂ) (hr : 0≤r) (V : Matrix m n ℂ) :
    ((Real.sqrt r.re:ℂ) • V)ᴴ*((Real.sqrt r.re:ℂ) • V)=r • (Vᴴ*V) := by
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have hs : star (Real.sqrt r.re:ℂ)=(Real.sqrt r.re:ℂ):=by simp
  rw [hs,←pow_two,nonnegative_complex_sqrt_square r hr]

def aliasScaledRows (L : ℕ) (z : Fin 4 → ℂ) (σ : Fin 3 → AddChar (ZMod L) ℂ) : Matrix (Fin 2) (Fin 3) ℂ:=
  (Real.sqrt (aliasResidueScale L z σ).re:ℂ) •
    spatialMaxwellRows (spatialMassVector L z σ) (spatialGradient L z)

/-- Two actual rows generate the entire scaled residue, with no omitted
phase, sign or multiplicity. -/
theorem aliasScaledRows_gram (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0)
    (σ : Fin 3 → AddChar (ZMod L) ℂ) :
    (aliasScaledRows L z σ)ᴴ*aliasScaledRows L z σ=
      aliasResidueScale L z σ • aliasResidueMatrix L z σ := by
  rw [aliasScaledRows,sqrt_smul_gram _ (aliasResidueScale_pos L z hz hgeneric σ).le,
    aliasResidueMatrix_gram L z hz hgeneric σ]

/-- The temporal matrix computes exactly the scalar factor in the actual
finite-depth Wilson conditional determinant product. -/
theorem actual_temporal_factor (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,(u (k+1) μ)^2=u k μ) (hunit : ∀k μ,‖u k μ‖=1)
    (ψ : AddChar (Site 4 n) ℂ) (hgeneric : ∀μ,1-(u 0 μ)^2*ψ (step μ)≠0) :
    modeDetFactor (modeGradient (fun μ=>(u 0 μ)^2) ψ)
      (diagonalFlow n α u j (barePropagator (fun ν=>(u (j+1) ν)^2)) ψ)=
      cycleSymbol ((u 0 0)^2*ψ (step 0))*
        (cyclicTemporalMatrix (2^(j+1)) α (noiseA (j+1)) (noiseB (j+1))
          (baseFinePhase n (j+1) ψ u)).det := by
  have hD : diagonalFlow n α u j (barePropagator (fun ν=>(u (j+1) ν)^2)) ψ=
      cyclicPropagator (2^(j+1)) α (noiseA (j+1)) (noiseB (j+1)) (baseFinePhase n (j+1) ψ u):=
    funext (diagonalFlow_bare_cyclic n j α u hu hunit ψ hgeneric)
  have hd : modeGradient (fun μ=>(u 0 μ)^2) ψ=
      (fun μ=>(baseFinePhase n (j+1) ψ u μ)^(2^(j+1))-1):=by
    funext μ
    rw [baseFinePhase_power n (j+1) ψ u hu]
    rfl
  rw [hD,hd,←cyclicTemporalMatrix_det _ _ _ _ _ (baseFinePhase_norm n (j+1) ψ u hunit)
    (fun μ=>by rw [baseFinePhase_power n (j+1) ψ u hu];exact hgeneric μ),
    baseFinePhase_power n (j+1) ψ u hu]


def phaseMassReal (z : Fin 4 → ℂ) : ℝ:=∑μ : Fin 4,‖z μ-1‖^2

lemma unit_cycleMass_eq_real (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1) :
    (∑μ : Fin 4,cycleSymbol (z μ))=(phaseMassReal z:ℂ) := by
  unfold phaseMassReal
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro μ _
  exact unit_cycleSymbol_eq_norm _ (hz μ)

lemma fine_cycleMass_inv_le_coarse (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0)
    (ξ : Fin 4 → AddChar (ZMod L) ℂ) :
    (∑μ : Fin 4,cycleSymbol (z μ*ξ μ 1))⁻¹≤
      (L:ℂ)^2*(∑μ : Fin 4,cycleSymbol ((z μ)^L))⁻¹ := by
  let c:=phaseMassReal (fun μ=>(z μ)^L)
  let f:=phaseMassReal (fun μ=>z μ*ξ μ 1)
  have hc : 0<c := by
    apply sum_pos' (fun μ _=>sq_nonneg _)
    refine ⟨0,mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr ?_)⟩
    intro he
    change (z 0)^L-1=0 at he
    exact hgeneric 0 (by rw [sub_eq_zero.mp he,sub_self])
  have hL : 0<(L:ℝ):=by exact_mod_cast (NeZero.pos L)
  have hcf : c≤(L:ℝ)^2*f := by
    dsimp [c,f,phaseMassReal]
    rw [mul_sum]
    apply sum_le_sum
    intro μ _
    have hq : ‖z μ*ξ μ 1‖=1:=by rw [norm_mul,hz,AddChar.norm_apply,one_mul]
    have he : (z μ*ξ μ 1)^L=(z μ)^L:=by rw [mul_pow,character_one_period,mul_one]
    simpa only [he] using unit_phase_power_square_le L _ hq
  have hdiv : c/(L:ℝ)^2≤f:=(div_le_iff₀ (pow_pos hL 2)).mpr (by simpa only [mul_comm] using hcf)
  have hi : f⁻¹≤(L:ℝ)^2*c⁻¹ := by
    have h:=one_div_le_one_div_of_le (div_pos hc (pow_pos hL 2)) hdiv
    calc
      _≤(c/(L:ℝ)^2)⁻¹:=by simpa only [one_div] using h
      _=_:=by rw [inv_div,div_eq_mul_inv]
  rw [unit_cycleMass_eq_real _ (fun μ=>by rw [norm_mul,hz,AddChar.norm_apply,one_mul]),
    unit_cycleMass_eq_real _ (fun μ=>by rw [norm_pow,hz,one_pow])]
  exact_mod_cast hi

/-- The exact cyclic Maxwell expression obeys the coarse massless envelope
for every positive cell size, including the actual dyadic blocks. -/
theorem cyclicBarePropagator_le_coarse (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0) (μ : Fin 4) :
    cyclicBarePropagator L z μ≤(∑ν : Fin 4,cycleSymbol ((z ν)^L))⁻¹ := by
  have hL : (0:ℂ)<L:=by exact_mod_cast (NeZero.pos L)
  have hc : 0<(∑ν : Fin 4,cycleSymbol ((z ν)^L)) :=
    sum_pos (fun ν _=>unit_cycleSymbol_pos (by rw [norm_pow,hz,one_pow]) (hgeneric ν)) univ_nonempty
  have hweight (ξ : Fin 4 → AddChar (ZMod L) ℂ) :
      0≤∏ν : Fin 4,cycleAliasWeight L (z ν) (ξ ν):=
    (prod_pos (fun ν _=>cycleAliasWeight_pos L _ (hz _) (hgeneric _) (ξ ν))).le
  have htotal : (∑ξ : Fin 4 → AddChar (ZMod L) ℂ,
      ∏ν : Fin 4,cycleAliasWeight L (z ν) (ξ ν))=1:=
    cyclicAliasWeight_total L z (fun ν=>unit_phase_ne_zero (hz ν)) hgeneric
  unfold cyclicBarePropagator
  calc
    _≤((L:ℂ)⁻¹)^2*∑ξ : Fin 4 → AddChar (ZMod L) ℂ,
        (∏ν : Fin 4,cycleAliasWeight L (z ν) (ξ ν))*1*
          ((L:ℂ)^2*(∑ν : Fin 4,cycleSymbol ((z ν)^L))⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (inv_nonneg.mpr hL.le) 2)
      apply sum_le_sum
      intro ξ _
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (cycleAliasWeight_le_one L _ (hz _) (hgeneric _) (ξ μ)) (hweight ξ))
        (fine_cycleMass_inv_le_coarse L z hz hgeneric ξ)
        (inv_nonneg.mpr (sum_nonneg (fun ν _=>
          (unit_cycleSymbol_pos (by rw [norm_mul,hz,AddChar.norm_apply,one_mul])
            (one_sub_mul_char_ne_zero L _ (hgeneric ν) (ξ ν))).le)))
        (mul_nonneg (hweight ξ) zero_le_one)
    _=_:=by
      simp only [mul_one,←sum_mul,htotal]
      field_simp [ne_of_gt hL]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedTemporal
