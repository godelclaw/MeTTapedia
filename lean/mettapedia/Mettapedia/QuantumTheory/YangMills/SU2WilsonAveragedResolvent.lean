import Mettapedia.ProbabilityTheory.FiniteRangeResolvent
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedAlias
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStiffness
/-!
# Spatial inverse bounds for the actual averaged Wilson joint tangent

The full coupled charged Gram matrix has upper quadratic rate
24+5 alpha/2, uniformly in volume, depth and compatible Cartan phases.
Every intermediate soft mismatch is retained; its mass bound telescopes.
The existing lower rate is 4*fixedNoiseRate(alpha,j)/pi^2, before volume
and flat background, with explicit depth dependence.

Each independent coordinate is placed in its ancestor cell on the original
coarse torus. This uses the existing circle sup pseudometric. Actual curl
and mismatch rows are supported within radius two of their projected row
origins, so the Gram matrix has range four. The finite-range resolvent
estimate gives inverse decay with q=C/(C+gamma), rate -log(q)/4 and
prefactor 1/(gamma*q), chosen before volume and compatible Cartan roots.
Near and coincident coordinates are included.

These are inverse-matrix estimates for the exact joint Haar tangent.
The lower rate, and hence this spatial rate, depend on depth. The separate
generated conditional gap is depth independent. Nonlinear conditional
covariances and curvature-relative finite-temperature entropy are not
consequences of this Gaussian estimate.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder Matrix Matrix.Norms.L2Operator
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedResolvent
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory SU2WilsonAveragedHaarFrames
open SU2WilsonAveragedCartanJets SU2WilsonAveragedGaussian SU2WilsonAveragedAlias
open SU2WilsonAveragedFourier MaxwellAveragedBackground MaxwellAveragedBackgroundSoft
open Mettapedia.ProbabilityTheory.GaussianQuadraticElimination

lemma extend_mass (n : ℕ) (a : RootIndex n → ℂ) :
    mass (extendFree n a)=∑i,‖a i‖^2 := by
  apply Eq.symm
  apply Fintype.sum_of_injective (freeEdge n) (freeEdge_injective n)
    (fun i=>‖a i‖^2) (fun e=>‖extendFree n a e‖^2)
  · intro e he
    have ht : IsTree e := by
      by_contra ht
      exact he (freeEdge_surjective n e ht)
    rw [extendFree_tree n a e ht,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0)]
  · intro i
    rw [extendFree_freeEdge]

lemma sum_noise_succ (n j : ℕ) (f : NoiseIndex n (j+1) → ℝ) :
    (∑i,f i)=(∑i : NoiseIndex n j,f (.inl i))+
      ∑i : RootIndex (scaleIndex n (j+1)),f (.inr i) := by
  change (∑i : NoiseIndex n j ⊕ RootIndex (scaleIndex n (j+1)),f i)=_
  exact Fintype.sum_sum_type _

lemma finest_mass_le (n : ℕ) : ∀j (a : NoiseIndex n j → ℂ),
    mass (finestAmplitude n j a)≤∑i,‖a i‖^2 := by
  intro j
  cases j with
  | zero=>intro a;exact (extend_mass n a).le
  | succ j=>
    intro a
    rw [show finestAmplitude n (j+1) a=extendFree (scaleIndex n (j+1)) (fun i=>a (.inr i)) from rfl,
      extend_mass,sum_noise_succ n j]
    exact le_add_of_nonneg_left (show (0:ℝ)≤∑i : NoiseIndex n j,‖a (.inl i)‖^2 from sum_nonneg (fun _ _=>sq_nonneg _))

lemma mismatch_bound (n j : ℕ) (u : ℕ → Fin 4 → ℂ) (hu : ∀k μ,‖u k μ‖=1)
    (a : NoiseIndex n j → ℂ) :
    chargedMismatch n j u a≤2*mass (parentAmplitude n j a)+(1/2:ℝ)*mass (finestAmplitude n j a) := by
  rw [chargedMismatch_eq_unanchored n j u hu]
  have hb:=mass_block_le (fun μ=>(u (j+1) μ)^2)
    (fun μ=>by rw [norm_pow,hu];norm_num) (finestAmplitude n j a)
  have hs:=sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 (scaleIndex n j))))=>
    norm_add_sq_le (parentAmplitude n j a l)
      (-block (fun μ=>(u (j+1) μ)^2) (finestAmplitude n j a) l))
  simp only [norm_neg,←sub_eq_add_neg,sum_add_distrib,←mul_sum] at hs
  change _≤2*mass (parentAmplitude n j a)+2*mass (block _ _ ) at hs
  linarith

lemma penalty_mass_upper (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hu : ∀k μ,‖u k μ‖=1) :
    ∀j (a : NoiseIndex n j → ℂ),
      chargedPenalty n u j a+2*mass (finestAmplitude n j a)≤(5/2:ℝ)*(∑i,‖a i‖^2) := by
  intro j
  induction j with
  | zero=>
    intro a
    have hm:=mismatch_bound n 0 u hu a
    have hp : mass (parentAmplitude n 0 a)=0:=by simp only [parentAmplitude,mass,Pi.zero_apply,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),sum_const_zero]
    rw [hp,mul_zero,zero_add] at hm
    change chargedMismatch n 0 u a+2*mass (extendFree n a)≤_
    change chargedMismatch n 0 u a≤(1/2:ℝ)*mass (extendFree n a) at hm
    rw [extend_mass] at hm ⊢
    change chargedMismatch n 0 u a+2*(∑i : RootIndex n,‖a i‖^2)≤(5/2:ℝ)*(∑i : RootIndex n,‖a i‖^2)
    linarith
  | succ j ih=>
    intro a
    have ho:=ih (fun i=>a (.inl i))
    have hm:=mismatch_bound n (j+1) u hu a
    change _≤2*mass (finestAmplitude n j (fun i=>a (.inl i)))+
      (1/2:ℝ)*mass (extendFree (scaleIndex n (j+1)) (fun i=>a (.inr i))) at hm
    change chargedMismatch n (j+1) u a+chargedPenalty n u j (fun i=>a (.inl i))+
      2*mass (extendFree (scaleIndex n (j+1)) (fun i=>a (.inr i)))≤_
    rw [extend_mass] at hm ⊢
    rw [sum_noise_succ n j]
    linarith

lemma gram_upper {α : ℝ} (hα : 0≤α) (n j : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,‖u k μ‖=1) (a : NoiseIndex n j → ℂ) :
    quadratic (gramMatrix n j α u) a≤(24+(5/2:ℝ)*α)*(∑i,‖a i‖^2) := by
  have he:=energy_le_mass (fun μ=>(u (j+1) μ)^2)
    (fun μ=>by rw [norm_pow,hu];norm_num) (finestAmplitude n j a)
  have hf:=finest_mass_le n j a
  have hp:=penalty_mass_upper n u hu j a
  have hn : 0≤mass (finestAmplitude n j a):=mass_nonneg _
  have hmul:=mul_le_mul_of_nonneg_left (show chargedPenalty n u j a≤(5/2:ℝ)*(∑i,‖a i‖^2) by linarith only [hp,hn]) hα
  have hq:=chargedTangentAction_eq_gram hα n j u hu a
  change (1/2:ℝ)*(energy (fun μ=>(u (j+1) μ)^2) (finestAmplitude n j a)+α*chargedPenalty n u j a)=
    (1/2:ℝ)*quadratic (gramMatrix n j α u) a at hq
  nlinarith only [he,hf,hmul,hq]

open SU2WilsonAveragedStability

def projectLink (n : ℕ) : (j : ℕ) → Link 4 (scaleIndex n j) → Link 4 n
  | 0,e=>e
  | j+1,e=>projectLink n j (halfLink e)

lemma projectLink_dist_le (n : ℕ) : ∀j (e f : Link 4 (scaleIndex n j)),
    dist (projectLink n j e) (projectLink n j f)≤dist e f := by
  intro j
  induction j with
  | zero=>intro e f;exact le_rfl
  | succ j ih=>intro e f;exact (ih (halfLink e) (halfLink f)).trans (dist_halfLink_le e f)

lemma projectLink_blockEdge (n j : ℕ) (l : Link 4 (scaleIndex n j)) :
    projectLink n (j+1) (blockEdge l 0)=projectLink n j l := by
  simp only [projectLink,halfLink_blockEdge]

def origin (n : ℕ) : (j : ℕ) → NoiseIndex n j → Link 4 n
  | 0,i=>projectLink n 1 (freeEdge n i)
  | j+1,.inl i=>origin n j i
  | j+1,.inr i=>projectLink n (j+2) (freeEdge (scaleIndex n (j+1)) i)

lemma finest_dependency (n j : ℕ) (a : NoiseIndex n j → ℂ) (e : Link 4 (scaleIndex n (j+1))) :
    finestAmplitude n j a e=0 ∨ ∃i,finestAmplitude n j a e=a i ∧
      origin n j i=projectLink n (j+1) e := by
  cases j with
  | zero=>
    by_cases ht : IsTree e
    · exact Or.inl (extendFree_tree n a e ht)
    · obtain ⟨i,rfl⟩:=freeEdge_surjective n e ht
      exact Or.inr ⟨i,extendFree_freeEdge n a i,rfl⟩
  | succ j=>
    by_cases ht : IsTree e
    · exact Or.inl (extendFree_tree (scaleIndex n (j+1)) (fun i=>a (.inr i)) e ht)
    · obtain ⟨i,rfl⟩:=freeEdge_surjective (scaleIndex n (j+1)) e ht
      exact Or.inr ⟨.inr i,extendFree_freeEdge (scaleIndex n (j+1)) (fun i=>a (.inr i)) i,rfl⟩

lemma parent_dependency (n j : ℕ) (a : NoiseIndex n j → ℂ) (e : Link 4 (scaleIndex n j)) :
    parentAmplitude n j a e=0 ∨ ∃i,parentAmplitude n j a e=a i ∧
      origin n j i=projectLink n j e := by
  cases j with
  | zero=>exact Or.inl rfl
  | succ j=>
    obtain hz|⟨i,hi,he⟩:=finest_dependency n j (fun i=>a (.inl i)) e
    · exact Or.inl hz
    · exact Or.inr ⟨.inl i,hi,he⟩

lemma finest_single_zero (n j : ℕ) (i : NoiseIndex n j)
    (e : Link 4 (scaleIndex n (j+1))) (c : Link 4 n) (R : ℝ)
    (hi : R<dist (origin n j i) c) (he : dist (projectLink n (j+1) e) c≤R) :
    finestAmplitude n j (Pi.single i (1:ℂ)) e=0 := by
  obtain hz|⟨k,hk,heq⟩:=finest_dependency n j (Pi.single i (1:ℂ)) e
  · exact hz
  · by_cases hki : k=i
    · subst k
      rw [heq] at hi
      exact False.elim (hi.not_ge he)
    · rw [hk,Pi.single_eq_of_ne hki]

lemma parent_single_zero (n j : ℕ) (i : NoiseIndex n j)
    (e : Link 4 (scaleIndex n j)) (c : Link 4 n) (R : ℝ)
    (hi : R<dist (origin n j i) c) (he : dist (projectLink n j e) c≤R) :
    parentAmplitude n j (Pi.single i (1:ℂ)) e=0 := by
  obtain hz|⟨k,hk,heq⟩:=parent_dependency n j (Pi.single i (1:ℂ)) e
  · exact hz
  · by_cases hki : k=i
    · subst k
      rw [heq] at hi
      exact False.elim (hi.not_ge he)
    · rw [hk,Pi.single_eq_of_ne hki]

lemma cell_project_dist (n j : ℕ) (l : Link 4 (scaleIndex n j))
    (ε : MaxwellAveragedBlock.Cell 4) :
    dist (projectLink n (j+1) (MaxwellAveragedBlock.cellPoint l.1 ε,l.2))
      (projectLink n j l)≤1 := by
  rw [←projectLink_blockEdge n j l]
  apply (projectLink_dist_le n (j+1) _ _).trans
  simpa only [blockEdge_zero] using cellPoint_base_dist_le l.1 ε l.2 l.2

lemma cell_next_project_dist (n j : ℕ) (l : Link 4 (scaleIndex n j))
    (ε : MaxwellAveragedBlock.Cell 4) :
    dist (projectLink n (j+1) (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2))
      (projectLink n j l)≤2 := by
  have hs:=(projectLink_dist_le n (j+1)
    (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2)
    (MaxwellAveragedBlock.cellPoint l.1 ε,l.2)).trans
      (step_base_dist_le (MaxwellAveragedBlock.cellPoint l.1 ε) l.2 l.2 l.2)
  have hc:=cell_project_dist n j l ε
  exact (dist_triangle _ (projectLink n (j+1) (MaxwellAveragedBlock.cellPoint l.1 ε,l.2)) _).trans
    (by linarith only [hs,hc])

lemma mismatch_single_zero (n j : ℕ) (u : ℕ → Fin 4 → ℂ) (i : NoiseIndex n j)
    (l : Link 4 (scaleIndex n j)) (hi : 2<dist (origin n j i) (projectLink n j l)) :
    mismatchL n j u (Pi.single i (1:ℂ)) l=0 := by
  have hp:=parent_single_zero n j i l (projectLink n j l) 2 hi (by simp)
  have hc (ε : MaxwellAveragedBlock.Cell 4) :=
    finest_single_zero n j i (MaxwellAveragedBlock.cellPoint l.1 ε,l.2)
      (projectLink n j l) 2 hi ((cell_project_dist n j l ε).trans (by norm_num))
  have hn (ε : MaxwellAveragedBlock.Cell 4) :=
    finest_single_zero n j i (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2)
      (projectLink n j l) 2 hi (cell_next_project_dist n j l ε)
  simp only [mismatchL_apply,Pi.sub_apply,MaxwellAveragedBackground.block,hp,hc,hn,
    mul_zero,zero_add,sub_zero,sum_const_zero]


def penaltyOrigin (n : ℕ) : (j : ℕ) → PenaltyRow n j → Link 4 n
  | 0,l=>l
  | j+1,.inl l=>projectLink n (j+1) l
  | j+1,.inr r=>penaltyOrigin n j r

def rowOrigin (n j : ℕ) : RowIndex n j → Link 4 n
  | .inl p=>projectLink n (j+1) (p.1,0)
  | .inr r=>penaltyOrigin n j r

lemma penalty_single_zero (n : ℕ) (u : ℕ → Fin 4 → ℂ) :
    ∀j (i : NoiseIndex n j) (r : PenaltyRow n j),
      2<dist (origin n j i) (penaltyOrigin n j r) → penaltyL n u j (Pi.single i 1) r=0 := by
  intro j
  induction j with
  | zero=>intro i r h;exact mismatch_single_zero n 0 u i r h
  | succ j ih=>
    intro i r h
    cases r with
    | inl l=>exact mismatch_single_zero n (j+1) u i l h
    | inr r=>
      cases i with
      | inl i=>
        change penaltyL n u j (fun k : NoiseIndex n j=>(Pi.single (Sum.inl i : NoiseIndex n j ⊕ RootIndex (scaleIndex n (j+1))) (1:ℂ) : NoiseIndex n j ⊕ RootIndex (scaleIndex n (j+1)) → ℂ) (Sum.inl k)) r=0
        have ha : (fun k : NoiseIndex n j=>(Pi.single (Sum.inl i : NoiseIndex n j ⊕ RootIndex (scaleIndex n (j+1))) (1:ℂ) : NoiseIndex n j ⊕ RootIndex (scaleIndex n (j+1)) → ℂ) (Sum.inl k))=Pi.single i 1 := by
          funext k
          simp only [Pi.single_apply,Sum.inl.injEq]
        rw [ha]
        exact ih i r h
      | inr i=>
        change penaltyL n u j (fun k : NoiseIndex n j=>(Pi.single (Sum.inr i : NoiseIndex n j ⊕ RootIndex (scaleIndex n (j+1))) (1:ℂ) : NoiseIndex n j ⊕ RootIndex (scaleIndex n (j+1)) → ℂ) (Sum.inl k)) r=0
        simp only [Pi.single_apply,Sum.inl_ne_inr,ite_false]
        change penaltyL n u j 0 r=0
        rw [map_zero,Pi.zero_apply]

lemma curl_single_zero (n j : ℕ) (u : ℕ → Fin 4 → ℂ) (i : NoiseIndex n j)
    (p : Plaquette 4 (scaleIndex n (j+1)))
    (hi : 2<dist (origin n j i) (projectLink n (j+1) (p.1,0))) :
    curlL (fun μ=>(u (j+1) μ)^2) (finestL n j (Pi.single i 1)) p=0 := by
  have hz (μ : Fin 4) := finest_single_zero n j i (p.1,μ)
    (projectLink n (j+1) (p.1,0)) 2 hi
    ((projectLink_dist_le n (j+1) _ _).trans (show dist ((p.1,μ) : Link 4 (scaleIndex n (j+1))) (p.1,0)≤2 by
      rw [(StrongCouplingCrossing.dist_link_eq_zero_iff (p.1,μ) (p.1,0)).mpr rfl];norm_num))
  have hs (μ ν : Fin 4) := finest_single_zero n j i (p.1+step μ,ν)
    (projectLink n (j+1) (p.1,0)) 2 hi
    ((projectLink_dist_le n (j+1) _ _).trans ((step_base_dist_le p.1 μ ν 0).trans (by norm_num)))
  simp only [curlL_apply,finestL_apply,curlAt,hz,hs,mul_zero,sub_zero,add_zero]

lemma rowMatrix_zero (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ)
    (r : RowIndex n j) (i : NoiseIndex n j)
    (hi : 2<dist (origin n j i) (rowOrigin n j r)) : rowMatrix n j α u r i=0 := by
  have he : rowMatrix n j α u r i=rowL n j α u (Pi.single i 1) r := by
    have h:=congrFun (rowMatrix_mulVec n j α u (Pi.single i 1)) r
    simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using h
  rw [he]
  cases r with
  | inl p=>exact curl_single_zero n j u i p hi
  | inr r=>
    change (Real.sqrt α:ℂ) • penaltyL n u j (Pi.single i 1) r=0
    rw [penalty_single_zero n u j i r hi,smul_zero]

lemma gramMatrix_range (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ)
    (i k : NoiseIndex n j) (h : 4<dist (origin n j i) (origin n j k)) :
    gramMatrix n j α u i k=0 := by
  rw [gramMatrix,Matrix.mul_apply]
  apply sum_eq_zero
  intro r _
  by_cases hir : 2<dist (origin n j i) (rowOrigin n j r)
  · rw [Matrix.conjTranspose_apply,rowMatrix_zero n j α u r i hir,star_zero,zero_mul]
  · have hkr : 2<dist (origin n j k) (rowOrigin n j r) := by
      have ht:=dist_triangle (origin n j i) (rowOrigin n j r) (origin n j k)
      rw [dist_comm (rowOrigin n j r) (origin n j k)] at ht
      have hri:=le_of_not_gt hir
      linarith
    rw [rowMatrix_zero n j α u r k hkr,mul_zero]


open SU2WilsonAveragedFixedRoot Mettapedia.ProbabilityTheory.FiniteRangeResolvent

def jointRate (α : ℝ) (j : ℕ) : ℝ:=4*fixedNoiseRate α j/Real.pi^2

def jointUpper (α : ℝ) : ℝ:=24+(5/2:ℝ)*α

def jointDecayFactor (α : ℝ) (j : ℕ) : ℝ:=jointUpper α/(jointUpper α+jointRate α j)

lemma jointRate_pos {α : ℝ} (hα : 0<α) (j : ℕ) : 0<jointRate α j:=by
  unfold jointRate
  exact div_pos (mul_pos (by norm_num) (fixedNoiseRate_pos hα j)) (sq_pos_of_pos Real.pi_pos)

lemma jointUpper_pos {α : ℝ} (hα : 0≤α) : 0<jointUpper α:=by unfold jointUpper;positivity

lemma jointDecayFactor_bounds {α : ℝ} (hα : 0<α) (j : ℕ) :
    0<jointDecayFactor α j ∧ jointDecayFactor α j<1 := by
  have hc:=jointUpper_pos hα.le
  have hg:=jointRate_pos hα j
  constructor
  · exact div_pos hc (add_pos hc hg)
  · apply (div_lt_one₀ (add_pos hc hg)).mpr
    linarith only [hg]

lemma gram_lower {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (a : NoiseIndex n j → ℂ) :
    jointRate α j*(∑i,‖a i‖^2)≤quadratic (gramMatrix n j α (fun k μ=>(b k μ:ℂ))) a := by
  have hlo:=chargedTangentAction_lower hα n j b hb a
  have hq:=chargedTangentAction_eq_gram hα.le n j (fun k μ=>(b k μ:ℂ))
    (fun k μ=>(b k μ).norm_coe) a
  change chargedTangentAction n j α (fun k μ=>(b k μ:ℂ)) a=
    (1/2:ℝ)*quadratic (gramMatrix n j α (fun k μ=>(b k μ:ℂ))) a at hq
  calc
    _=2*((2*fixedNoiseRate α j/Real.pi^2)*(∑i,‖a i‖^2)):=by unfold jointRate;ring
    _≤2*chargedTangentAction n j α (fun k μ=>(b k μ:ℂ)) a:=
      mul_le_mul_of_nonneg_left hlo (by norm_num)
    _=_:=by linarith only [hq]

/-- Geometric inverse decay for the actual full coupled tangent. Both constants
precede volume and compatible constant Cartan backgrounds; depth is explicit. -/
theorem gram_inverse_geometric {α : ℝ} (hα : 0<α) (j : ℕ) (n : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (N : ℕ) (i k : NoiseIndex n j) (hd : 4*(N:ℝ)≤dist (origin n j i) (origin n j k)) :
    ‖(gramMatrix n j α (fun k μ=>(b k μ:ℂ)))⁻¹ i k‖≤(jointDecayFactor α j)^N/jointRate α j := by
  let : PseudoMetricSpace (NoiseIndex n j):=PseudoMetricSpace.induced (origin n j) inferInstance
  have hg:=jointRate_pos hα j
  have hc:=jointUpper_pos hα.le
  have hm : jointRate α j<jointUpper α+jointRate α j:=by linarith only [hc]
  have hsum:=add_pos hc hg
  have hhi (a : NoiseIndex n j → ℂ) :
      quadratic (gramMatrix n j α (fun k μ=>(b k μ:ℂ))) a≤
        (jointUpper α+jointRate α j)*(∑i,‖a i‖^2) := by
    apply (gram_upper hα.le n j _ (fun k μ=>(b k μ).norm_coe) a).trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hg.le) (sum_nonneg (fun _ _=>sq_nonneg _))
  have hrange : FiniteRange (gramMatrix n j α (fun k μ=>(b k μ:ℂ))) 4 :=
    gramMatrix_range n j α _
  have he:=inverse_entry_geometric _ (gramMatrix_posDef hα n j b hb) hg hm
    (by norm_num : (0:ℝ)<4) (gram_lower hα n j b hb) hhi hrange N i k (by change (N:ℝ)*4≤dist (origin n j i) (origin n j k);linarith only [hd])
  have hq : 1-jointRate α j/(jointUpper α+jointRate α j)=jointDecayFactor α j := by
    unfold jointDecayFactor
    field_simp [hsum.ne']
    ring
  simpa only [hq] using he


def jointDecayRate (α : ℝ) (j : ℕ) : ℝ:=-Real.log (jointDecayFactor α j)/4

lemma jointDecayRate_pos {α : ℝ} (hα : 0<α) (j : ℕ) : 0<jointDecayRate α j :=
  div_pos (neg_pos.mpr (Real.log_neg (jointDecayFactor_bounds hα j).1
    (jointDecayFactor_bounds hα j).2)) (by norm_num)

/-- A spatial bound in the existing coarse torus metric. Constants precede
volume and compatible constant Cartan backgrounds, with depth explicit. -/
theorem gram_inverse_exponential {α : ℝ} (hα : 0<α) (j : ℕ) (n : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (i k : NoiseIndex n j) :
    ‖(gramMatrix n j α (fun k μ=>(b k μ:ℂ)))⁻¹ i k‖≤
      (jointRate α j*jointDecayFactor α j)⁻¹*
        Real.exp (-jointDecayRate α j*dist (origin n j i) (origin n j k)) := by
  let d:=dist (origin n j i) (origin n j k)
  have hf : 4*(⌊d/4⌋₊:ℝ)≤d:=by
    have h:=(le_div_iff₀ (by norm_num : (0:ℝ)<4)).mp
      (Nat.floor_le (div_nonneg (show 0≤d from dist_nonneg) (by norm_num : (0:ℝ)≤4)))
    linarith only [h]
  have he:=gram_inverse_geometric hα j n b hb ⌊d/4⌋₊ i k hf
  have hq:=jointDecayFactor_bounds hα j
  have hp:=div_le_div_of_nonneg_right (geometric_floor_bound (R:=4) (d:=d) hq.1 hq.2)
    (jointRate_pos hα j).le
  apply he.trans (hp.trans_eq ?_)
  change (jointDecayFactor α j)⁻¹*Real.exp (Real.log (jointDecayFactor α j)/4*d)/jointRate α j=_
  unfold jointDecayRate
  rw [show -(-Real.log (jointDecayFactor α j)/4)*d=Real.log (jointDecayFactor α j)/4*d by ring]
  simp only [_root_.mul_inv_rev,div_eq_mul_inv]
  ring

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedResolvent
