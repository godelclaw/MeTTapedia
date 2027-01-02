/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonReferenceInterfaces
import Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingLocality
import Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingEnergy
import Mettapedia.QuantumTheory.YangMills.WilsonWeightComparison
import Mettapedia.QuantumTheory.YangMills.WilsonKernelCompletion

/-!
# Remote exterior comparison for the complete kinetic reference

The integer-path reference, including its signed winding reconstruction,
has exponentially small dependence of regional energy increments on a
remote exterior. The rate and budget are chosen before volume, reference
depth, regions and arbitrary group fields. Ordered connector supports
remain in the estimates.

The resulting comparison of normalized regional Haar weights cancels remote
vacuum factors. With an explicit logarithmic buffer, the density ratio is
at most `exp(card S)`. The actual normalized averaged kernel contributes
exactly zero to the rectangular energy increment once the buffer is at
least twelve fine-lattice units. Its fine-field-dependent one-link
normalizers are retained. The comparison therefore also holds for the
completed-reference conditional weight multiplied by that kernel, for every
retained field and every real kernel parameter.

The buffer contains at most an explicit constant times
`card S * (1 + log beta)^4` links in four dimensions, uniformly in volume
and reference depth. Regional observables are the same functions of the
integrated variables under both normalized laws.

The reference is not identified with the actual generated prior. This
comparison does not pay the local collar, prove an exponential bad-region
price, control cutoff or normalizer derivatives, or establish a signed
curvature reserve. Those estimates must retain the generated remainder and
the actual regional partition function.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Finset MeasureTheory
open scoped Classical Quaternion Topology
namespace Mettapedia.QuantumTheory.YangMills.WilsonReferenceBoundaryLocality

section Supported
variable {ι E : Type*} [DecidableEq ι] [PseudoMetricSpace ι]

def rectangle (f : (ι→E)→ℝ) (S : Finset ι) (ξ ζ : ι→E) (u v : S→E) : ℝ :=
  f (Function.updateFinset ξ S u)-f (Function.updateFinset ξ S v)-
    f (Function.updateFinset ζ S u)+f (Function.updateFinset ζ S v)

omit [PseudoMetricSpace ι] in
lemma rectangle_zero_disjoint (D S : Finset ι) (f : (ι→E)→ℝ)
    (hd : ∀A B,(∀e∈D,A e=B e)→f A=f B)
    (hdis : ∀e∈S,e∉D) (ξ ζ : ι→E) (u v : S→E) :
    rectangle f S ξ ζ u v=0 := by
  have hh (b : ι→E) : f (Function.updateFinset b S u)=f (Function.updateFinset b S v):=by
    apply hd
    intro e he
    have h : e∉S:=fun hs=>hdis e hs he
    simp only [Function.updateFinset,dite_eq_right h]
  unfold rectangle
  rw [hh ξ,hh ζ]
  ring

lemma rectangle_zero_near (D S : Finset ι) (f : (ι→E)→ℝ)
    (hd : ∀A B,(∀e∈D,A e=B e)→f A=f B)
    (ξ ζ : ι→E) (u v : S→E) {R : ℝ}
    (hnear : ∀e∈S,∀k,k∉S→dist e k≤R→ξ k=ζ k)
    (hcover : ∀k∈D,k∉S→∃e∈S,dist e k≤R) :
    rectangle f S ξ ζ u v=0 := by
  have hh (w : S→E) : f (Function.updateFinset ξ S w)=f (Function.updateFinset ζ S w):=by
    apply hd
    intro k hk
    by_cases h : k∈S
    · simp only [Function.updateFinset,dite_eq_left h]
    · obtain ⟨e,he,hdist⟩:=hcover k hk h
      simpa only [Function.updateFinset,dite_eq_right h] using hnear e he k h hdist
  unfold rectangle
  rw [hh u,hh v]
  ring

omit [PseudoMetricSpace ι] in
lemma rectangle_abs (f : (ι→E)→ℝ) (S : Finset ι) (ξ ζ : ι→E) (u v : S→E)
    {M : ℝ} (hb : ∀A,|f A|≤M) : |rectangle f S ξ ζ u v|≤4*M := by
  unfold rectangle
  have h1:=abs_sub (f (Function.updateFinset ξ S u)) (f (Function.updateFinset ξ S v))
  have h2:=abs_sub (f (Function.updateFinset ξ S u)-f (Function.updateFinset ξ S v))
    (f (Function.updateFinset ζ S u))
  have h3:=abs_add_le
    (f (Function.updateFinset ξ S u)-f (Function.updateFinset ξ S v)-f (Function.updateFinset ζ S u))
    (f (Function.updateFinset ζ S v))
  linarith [hb (Function.updateFinset ξ S u),hb (Function.updateFinset ξ S v),
    hb (Function.updateFinset ζ S u),hb (Function.updateFinset ζ S v)]

lemma rectangle_weighted (D S : Finset ι) (f : (ι→E)→ℝ)
    (hd : ∀A B,(∀e∈D,A e=B e)→f A=f B)
    (ξ ζ : ι→E) (u v : S→E) {M η R L : ℝ}
    (hM : 0≤M) (hb : ∀A,|f A|≤M) (hη : 0≤η)
    (hdiam : ∀e∈D,∀k∈D,dist e k≤L)
    (hnear : ∀e∈S,∀k,k∉S→dist e k≤R→ξ k=ζ k) :
    |rectangle f S ξ ζ u v|≤
      4*Real.exp (-η*R)*(∑e∈S,if e∈D then Real.exp (η*L)*M else 0) := by
  by_cases hi : ∃e∈S,e∈D
  · obtain ⟨e,he,heD⟩:=hi
    by_cases hL : L≤R
    · rw [rectangle_zero_near D S f hd ξ ζ u v hnear
        (fun k hk _=>⟨e,he,(hdiam e heD k hk).trans hL⟩),abs_zero]
      exact mul_nonneg (by positivity) (sum_nonneg (fun _ _=>by split_ifs <;> positivity))
    · have hp : 1≤Real.exp (-η*R)*Real.exp (η*L):=by
        rw [←Real.exp_add]
        rw [←Real.exp_zero]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg hη (show 0≤L-R by linarith)]
      have hs : Real.exp (η*L)*M≤∑e∈S,if e∈D then Real.exp (η*L)*M else 0 := by
        simpa only [ite_eq_left heD] using single_le_sum
          (f:=fun e=>if e∈D then Real.exp (η*L)*M else 0)
          (fun _ _=>by split_ifs <;> positivity) he
      have hm:=mul_le_mul_of_nonneg_right hp hM
      calc
        _≤4*M:=rectangle_abs f S ξ ζ u v hb
        _≤4*Real.exp (-η*R)*(Real.exp (η*L)*M):=by nlinarith
        _≤_:=mul_le_mul_of_nonneg_left hs (by positivity)
  · rw [rectangle_zero_disjoint D S f hd (by simpa only [not_exists,not_and] using hi) ξ ζ u v,abs_zero]
    exact mul_nonneg (by positivity) (sum_nonneg (fun _ _=>by split_ifs <;> positivity))

omit [PseudoMetricSpace ι] in
lemma rectangle_sum {κ : Type*} (T : Finset κ) (f : κ→(ι→E)→ℝ)
    (S : Finset ι) (ξ ζ : ι→E) (u v : S→E) :
    rectangle (fun A=>∑i∈T,f i A) S ξ ζ u v=∑i∈T,rectangle (f i) S ξ ζ u v:=by
  simp only [rectangle,sum_sub_distrib,sum_add_distrib]

/-- A rooted weighted support bound controls remote exterior increments. -/
lemma sum_rectangle_bound {κ : Type*} (T : Finset κ) (D : κ→Finset ι)
    (f : κ→(ι→E)→ℝ) (M L : κ→ℝ) (S : Finset ι) (ξ ζ : ι→E) (u v : S→E)
    {η R C : ℝ} (hη : 0≤η)
    (hd : ∀i∈T,∀A B,(∀e∈D i,A e=B e)→f i A=f i B)
    (hM : ∀i∈T,0≤M i) (hb : ∀i∈T,∀A,|f i A|≤M i)
    (hdiam : ∀i∈T,∀e∈D i,∀k∈D i,dist e k≤L i)
    (hnear : ∀e∈S,∀k,k∉S→dist e k≤R→ξ k=ζ k)
    (hrow : ∀e∈S,(∑i∈T,if e∈D i then Real.exp (η*L i)*M i else 0)≤C) :
    |rectangle (fun A=>∑i∈T,f i A) S ξ ζ u v|≤
      4*Real.exp (-η*R)*C*(S.card:ℝ) := by
  rw [rectangle_sum]
  calc
    _≤∑i∈T,|rectangle (f i) S ξ ζ u v|:=abs_sum_le_sum_abs _ _
    _≤∑i∈T,4*Real.exp (-η*R)*(∑e∈S,if e∈D i then Real.exp (η*L i)*M i else 0):=
      sum_le_sum (fun i hi=>rectangle_weighted (D i) S (f i) (hd i hi) ξ ζ u v
        (hM i hi) (hb i hi) hη (hdiam i hi) hnear)
    _=4*Real.exp (-η*R)*(∑e∈S,∑i∈T,if e∈D i then Real.exp (η*L i)*M i else 0):=by
      rw [←mul_sum,sum_comm]
    _≤4*Real.exp (-η*R)*(∑_e∈S,C):=mul_le_mul_of_nonneg_left
      (sum_le_sum hrow) (by positivity)
    _=_:=by simp only [sum_const,nsmul_eq_mul];ring

end Supported

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedBlock
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedPaths
open WilsonKineticReference WilsonKineticResponse WilsonKineticLocality
open WilsonKineticWinding WilsonReferenceInterfaces SU2WilsonBlockIntegration
open Mettapedia.Combinatorics.PolymerGas

def boundaryRate : ℝ:=factorDecayRate/1024
lemma boundaryRate_pos : 0<boundaryRate := by unfold boundaryRate;positivity [factorDecayRate_pos]
def pairLength {n : ℕ} (p : Plaquette 4 n) (y z : Site 4 n) : ℝ :=
  2*(connectorLength p.1 y:ℝ)+4+(2*(connectorLength p.1 z:ℝ)+4)

lemma pair_diameter {n : ℕ} (p : Plaquette 4 n) (y z : Site 4 n)
    (e : Link 4 n) (he : e∈pairEdges p y z) (f : Link 4 n) (hf : f∈pairEdges p y z) :
    dist e f≤4*pairLength p y z := by
  have h1:=pairEdges_distance_le p y z e he
  have h2:=pairEdges_distance_le p y z f hf
  have h3:=dist_triangle e (p.1,(0:Fin 4)) f
  rw [dist_comm (p.1,(0:Fin 4)) f] at h3
  unfold pairLength
  linarith

def shortPairSum {n : ℕ} (j : ℕ) (U : Field n) : ℝ :=
  ∑p : Plaquette 4 n,∑y : Site 4 n,∑z : Site 4 n,pairTerm j p y z U

theorem shortPair_rectangle {n : ℕ} (j : ℕ) (S : Finset (Link 4 n))
    (ξ ζ : Field n) (u v : S→SU2) {R : ℝ}
    (hnear : ∀e∈S,∀k,k∉S→dist e k≤R→ξ k=ζ k) :
    |rectangle (shortPairSum j) S ξ ζ u v|≤
      4*Real.exp (-boundaryRate*R)*(6*Real.exp (factorDecayRate/8)*pairResponseBudget 1)*(S.card:ℝ) := by
  let I:=Plaquette 4 n×(Site 4 n×Site 4 n)
  have hh:=sum_rectangle_bound (univ : Finset I)
    (fun q=>pairEdges q.1 q.2.1 q.2.2) (fun q=>pairTerm j q.1 q.2.1 q.2.2)
    (fun q=>pairJetMajorant j q.1 q.2.1 q.2.2 0) (fun q=>4*pairLength q.1 q.2.1 q.2.2)
    S ξ ζ u v boundaryRate_pos.le
    (fun q _=>pairTerm_depends j q.1 q.2.1 q.2.2)
    (fun q _=>pairJetMajorant_nonneg _ _ _ _ _)
    (fun q _=>abs_pairTerm_le j q.1 q.2.1 q.2.2)
    (fun q _=>pair_diameter q.1 q.2.1 q.2.2) hnear
    (C:=6*Real.exp (factorDecayRate/8)*pairResponseBudget 1) (fun e _=>by
      have he:=lengthWeighted_incidence_le n j e 0
        (ε:=4*boundaryRate) (by unfold boundaryRate;linarith [factorDecayRate_pos])
      convert he using 1
      simp only [I,Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro pl _
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro z _
      split_ifs <;> first | rfl | (unfold lengthWeightedMajorant pairLength;congr 2;ring))
  change |rectangle (fun U=>∑p : Plaquette 4 n,∑y : Site 4 n,∑z : Site 4 n,pairTerm j p y z U) S ξ ζ u v|≤_
  simpa only [I,Fintype.sum_prod_type] using hh

def localWilsonSum {n : ℕ} (U : Field n) : ℝ :=
  ∑p : Plaquette 4 n,wilsonReserve*potential (holonomy (fun i=>U (linkAt p i)))

theorem localWilson_rectangle {n : ℕ} (S : Finset (Link 4 n))
    (ξ ζ : Field n) (u v : S→SU2) {R : ℝ}
    (hnear : ∀e∈S,∀k,k∉S→dist e k≤R→ξ k=ζ k) :
    |rectangle localWilsonSum S ξ ζ u v|≤
      4*Real.exp (-boundaryRate*R)*(128*wilsonReserve*Real.exp (2*boundaryRate))*(S.card:ℝ) := by
  have hh:=sum_rectangle_bound (univ : Finset (Plaquette 4 n)) support
    (fun p U=>wilsonReserve*potential (holonomy (fun i=>U (linkAt p i))))
    (fun _=>2*wilsonReserve) (fun _=>2)
    S ξ ζ u v boundaryRate_pos.le
    (by
      intro p _ A B h
      congr 3
      funext i
      exact h (linkAt p i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
    (fun _ _=>by positivity [wilsonReserve_pos])
    (by
      intro p _ U
      rw [abs_mul,abs_of_pos wilsonReserve_pos,
        abs_of_nonneg (potential_bounds _).1]
      nlinarith only [(potential_bounds (holonomy (fun i=>U (linkAt p i)))).2,wilsonReserve_pos])
    (by
      intro p _ e he f hf
      have h1:=support_distance_le_one p e he
      have h2:=support_distance_le_one p f hf
      have h3:=dist_triangle e (p.1,(0:Fin 4)) f
      rw [dist_comm (p.1,(0:Fin 4)) f] at h3
      linarith)
    hnear (C:=128*wilsonReserve*Real.exp (2*boundaryRate)) (by
      intro e _
      have hc : (∑p : Plaquette 4 n,if e∈support p then (1:ℝ) else 0)≤64 := by
        have h:=card_incident_le 4 n e
        rw [←sum_filter]
        simpa only [sum_const,nsmul_eq_mul,mul_one] using (show
          ((univ.filter (fun p : Plaquette 4 n=>e∈support p)).card:ℝ)≤64 by exact_mod_cast h)
      have he : (∑p : Plaquette 4 n,if e∈support p then Real.exp (boundaryRate*2)*(2*wilsonReserve) else 0)=
          Real.exp (boundaryRate*2)*(2*wilsonReserve)*(∑p : Plaquette 4 n,if e∈support p then (1:ℝ) else 0):=by
        rw [mul_sum]
        apply sum_congr rfl
        intro p _
        split_ifs <;> ring
      rw [he]
      have h:=mul_le_mul_of_nonneg_left hc (by positivity [wilsonReserve_pos] : 0≤Real.exp (boundaryRate*2)*(2*wilsonReserve))
      exact h.trans_eq (by rw [mul_comm boundaryRate 2];ring))
  exact hh


abbrev IntegerPair := (Fin 4 → ℤ)×(Fin 4 → ℤ)

def finiteWindingSum {n : ℕ} (j : ℕ) (Q : Finset IntegerPair) (U : Field n) : ℝ :=
  ∑pl : Plane 4,∑b : Bool,∑q : Q,∑x : Site 4 n,windingPairTerm j U (x,pl) b q.val.1 q.val.2

lemma finiteWinding_incidence {n : ℕ} (j : ℕ) (Q : Finset IntegerPair) (e : Link 4 n) :
    (∑pl : Plane 4,∑b : Bool,∑q : Q,∑x : Site 4 n,
      if e∈windingPairEdges (x,pl) q.val.1 q.val.2 then
        Real.exp (boundaryRate*treeLength (windingPairEdges (x,pl) q.val.1 q.val.2))*
          ‖windingPairInteraction j (x,pl) b q.val.1 q.val.2‖ else 0)≤
      windingSupportBudget 0 := by
  let v : Plane 4→Bool→IntegerPair→Site 4 n→ℝ :=
    fun pl b q x=>if q∈Q then ‖windingPairInteraction j (x,pl) b q.1 q.2‖ else 0
  have h:=windingPair_rooted_majorant j e 0
    (ε:=boundaryRate/2) (by positivity [boundaryRate_pos])
    (by unfold boundaryRate;linarith [factorDecayRate_pos]) v
    (by intro pl b q x;dsimp [v];split_ifs <;> positivity)
    (by
      intro pl b q x
      dsimp [v]
      split_ifs
      · simpa only [pow_zero,mul_one] using norm_windingPairInteraction_le j (x,pl) b q.1 q.2
      · positivity)
    (by
      intro pl b q hq x
      dsimp [v]
      rw [windingPairInteraction_zero_of_length j (x,pl) b q.1 q.2 hq,norm_zero]
      simp)
  have he : Real.exp (-factorDecayRate*(n+3:ℝ)/32)≤1:=by
    rw [←Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have := factorDecayRate_pos
    have : (0:ℝ)≤n:=Nat.cast_nonneg n
    nlinarith
  have hW : 0≤windingSupportBudget 0:=by
    unfold windingSupportBudget
    positivity [integerResponseOrder_pos 1]
  apply le_trans _ (h.trans ((mul_le_mul_of_nonneg_left he hW).trans_eq (mul_one _)))
  apply sum_le_sum
  intro pl _
  apply sum_le_sum
  intro b _
  rw [tsum_eq_sum (s:=Q) (by
    intro q hq
    apply sum_eq_zero
    intro x _
    dsimp [v]
    simp only [ite_eq_right hq,mul_zero,ite_self])]
  rw [←sum_attach Q]
  apply sum_le_sum
  intro q _
  apply sum_le_sum
  intro x _
  dsimp [v]
  rw [ite_eq_left q.property]
  split_ifs
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have hc : (0:ℝ)≤(windingPairEdges (x,pl) q.val.1 q.val.2).card:=Nat.cast_nonneg _
    nlinarith only [mul_nonneg boundaryRate_pos.le hc]
  · exact le_rfl

theorem finiteWinding_rectangle {n : ℕ} (j : ℕ) (Q : Finset IntegerPair)
    (S : Finset (Link 4 n)) (ξ ζ : Field n) (u v : S→SU2) {R : ℝ}
    (hnear : ∀e∈S,∀k,k∉S→dist e k≤R→ξ k=ζ k) :
    |rectangle (finiteWindingSum j Q) S ξ ζ u v|≤
      4*Real.exp (-boundaryRate*R)*windingSupportBudget 0*(S.card:ℝ) := by
  let I:=Plane 4×(Bool×(Q×Site 4 n))
  have hh:=sum_rectangle_bound (univ : Finset I)
    (fun i=>windingPairEdges (i.2.2.2,i.1) i.2.2.1.val.1 i.2.2.1.val.2)
    (fun i U=>windingPairTerm j U (i.2.2.2,i.1) i.2.1 i.2.2.1.val.1 i.2.2.1.val.2)
    (fun i=>‖windingPairInteraction j (i.2.2.2,i.1) i.2.1 i.2.2.1.val.1 i.2.2.1.val.2‖)
    (fun i=>treeLength (windingPairEdges (i.2.2.2,i.1) i.2.2.1.val.1 i.2.2.1.val.2))
    S ξ ζ u v boundaryRate_pos.le
    (fun i _ A B=>windingPairTerm_depends j A B (i.2.2.2,i.1) i.2.1 i.2.2.1.val.1 i.2.2.1.val.2)
    (fun i _=>norm_nonneg _)
    (fun i _ U=>by exact (windingPairInteraction j (i.2.2.2,i.1) i.2.1 i.2.2.1.val.1 i.2.2.1.val.2).norm_coe_le_norm U)
    (fun i _ e he k hk=>dist_le_treeLength he hk) hnear
    (C:=windingSupportBudget 0) (by
      intro e _
      simpa only [I,Fintype.sum_prod_type] using finiteWinding_incidence j Q e)
  change |rectangle (fun U=>∑pl : Plane 4,∑b : Bool,∑q : Q,∑x : Site 4 n,windingPairTerm j U (x,pl) b q.val.1 q.val.2) S ξ ζ u v|≤_
  simpa only [I,Fintype.sum_prod_type] using hh


def fullWindingSum {n : ℕ} (j : ℕ) (U : Field n) : ℝ :=
  ∑pl : Plane 4,∑b : Bool,∑x : Site 4 n,∑'q : IntegerPair,windingPairTerm j U (x,pl) b q.1 q.2

lemma finiteWinding_tendsto {n : ℕ} (j : ℕ) (U : Field n) :
    Filter.Tendsto (fun Q : Finset IntegerPair=>finiteWindingSum j Q U) Filter.atTop
      (𝓝 (fullWindingSum j U)) := by
  unfold finiteWindingSum fullWindingSum
  apply tendsto_finsetSum
  intro pl _
  apply tendsto_finsetSum
  intro b _
  have h:=hasSum_sum (s:=univ) (fun x _=>(summable_windingPairTerm j U (x,pl) b).hasSum)
  have hsum (Q : Finset IntegerPair) :
      (∑q : Q,∑x : Site 4 n,windingPairTerm j U (x,pl) b q.val.1 q.val.2)=
        ∑q∈Q,∑x : Site 4 n,windingPairTerm j U (x,pl) b q.1 q.2:=
    sum_coe_sort Q (fun q=>∑x : Site 4 n,windingPairTerm j U (x,pl) b q.1 q.2)
  simp_rw [hsum]
  exact h

theorem fullWinding_rectangle {n : ℕ} (j : ℕ)
    (S : Finset (Link 4 n)) (ξ ζ : Field n) (u v : S→SU2) {R : ℝ}
    (hnear : ∀e∈S,∀k,k∉S→dist e k≤R→ξ k=ζ k) :
    |rectangle (fullWindingSum j) S ξ ζ u v|≤
      4*Real.exp (-boundaryRate*R)*windingSupportBudget 0*(S.card:ℝ) := by
  have h:=(((finiteWinding_tendsto j (Function.updateFinset ξ S u)).sub
    (finiteWinding_tendsto j (Function.updateFinset ξ S v))).sub
    (finiteWinding_tendsto j (Function.updateFinset ζ S u))).add
    (finiteWinding_tendsto j (Function.updateFinset ζ S v))
  exact le_of_tendsto h.abs (Filter.Eventually.of_forall (fun Q=>finiteWinding_rectangle j Q S ξ ζ u v hnear))

lemma fullWindingSum_eq {n : ℕ} (j : ℕ) (U : Field n) :
    fullWindingSum j U=∑p : Plaquette 4 n,kineticHolonomyTerm j U p := by
  simp only [fullWindingSum,kineticHolonomyTerm_eq_pairSum,Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro pl _
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [add_comm]

def boundaryBudget : ℝ :=
  128*wilsonReserve*Real.exp (2*boundaryRate)+
    6*Real.exp (factorDecayRate/8)*pairResponseBudget 1+windingSupportBudget 0

lemma boundaryBudget_pos : 0<boundaryBudget := by
  unfold boundaryBudget windingSupportBudget pairResponseBudget
  positivity [wilsonReserve_pos,integerResponseOrder_pos 1,responseOrder_pos 1]

lemma full_energy_eq {n : ℕ} (j : ℕ) (U : Field n) :
    integerEnergy j univ U=localWilsonSum U+shortPairSum j U+fullWindingSum j U := by
  rw [integerEnergy_eq_completed,fullWindingSum_eq]
  congr 1
  simp only [WilsonKineticReference.energy,energyTerm_eq_pairs,sum_add_distrib,
    localWilsonSum,shortPairSum]

/-- Complete reference locality, including every winding contribution. -/
theorem integerEnergy_rectangle {n : ℕ} (j : ℕ)
    (S : Finset (Link 4 n)) (ξ ζ : Field n) (u v : S→SU2) {R : ℝ}
    (hnear : ∀e∈S,∀k,k∉S→dist e k≤R→ξ k=ζ k) :
    |rectangle (integerEnergy j univ) S ξ ζ u v|≤
      4*Real.exp (-boundaryRate*R)*boundaryBudget*(S.card:ℝ) := by
  have he : rectangle (integerEnergy j univ) S ξ ζ u v=
      rectangle localWilsonSum S ξ ζ u v+rectangle (shortPairSum j) S ξ ζ u v+
        rectangle (fullWindingSum j) S ξ ζ u v := by
    simp only [rectangle,full_energy_eq]
    ring
  rw [he]
  have h1:=localWilson_rectangle S ξ ζ u v hnear
  have h2:=shortPair_rectangle j S ξ ζ u v hnear
  have h3:=fullWinding_rectangle j S ξ ζ u v hnear
  have h4:=abs_add_le (rectangle localWilsonSum S ξ ζ u v) (rectangle (shortPairSum j) S ξ ζ u v)
  have h5:=abs_add_le (rectangle localWilsonSum S ξ ζ u v+rectangle (shortPairSum j) S ξ ζ u v)
    (rectangle (fullWindingSum j) S ξ ζ u v)
  unfold boundaryBudget
  nlinarith only [h1,h2,h3,h4,h5]


section Comparison
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]
open WilsonBlockElimination WilsonWeightComparison

/-- Cross products compare normalized laws without a separate vacuum bound. -/
lemma ratio_le_of_cross (W V : C(X,ℝ)) (hW : ∀x,0<W x) (hV : ∀x,0<V x)
    {C : ℝ} (hcross : ∀x y,V x*W y≤C*W x*V y) (x : X) :
    ratio μ W V hW x≤C := by
  have hi : V x*(∫y,W y ∂μ)≤C*W x*(∫y,V y ∂μ):=by
    rw [←integral_const_mul,←integral_const_mul]
    exact integral_mono
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by fun_prop))
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by fun_prop)) (hcross x)
  have hz:=partition_pos μ V hV
  have he : ratio μ W V hW x=V x*(∫y,W y ∂μ)/(W x*(∫y,V y ∂μ)):=by
    unfold ratio
    dsimp only [ContinuousMap.coe_mk]
    ring
  rw [he]
  apply (div_le_iff₀ (mul_pos (hW x) hz)).mpr
  exact hi.trans_eq (by ring)

def boltzmann (β : ℝ) (E : C(X,ℝ)) : C(X,ℝ):=
  ⟨fun x=>Real.exp (-β*E x),by fun_prop⟩
omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma boltzmann_pos (β : ℝ) (E : C(X,ℝ)) (x : X) : 0<boltzmann β E x:=Real.exp_pos _

lemma ratio_le_of_energy_oscillation (E H : C(X,ℝ)) {β δ : ℝ} (hβ : 0≤β)
    (h : ∀x y,|E x-E y-H x+H y|≤δ) (x : X) :
    ratio μ (boltzmann β H) (boltzmann β E) (boltzmann_pos β H) x≤Real.exp (β*δ) := by
  apply ratio_le_of_cross μ _ _ (boltzmann_pos β H) (boltzmann_pos β E) (x:=x)
  intro u v
  change Real.exp (-β*E u)*Real.exp (-β*H v)≤
    Real.exp (β*δ)*Real.exp (-β*H u)*Real.exp (-β*E v)
  rw [←Real.exp_add,←Real.exp_add,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hh:=mul_le_mul_of_nonneg_left (abs_le.mp (h u v)).1 hβ
  nlinarith only [hh]

end Comparison


open WilsonBlockElimination WilsonWeightComparison

def regionalEnergy {n : ℕ} (j : ℕ) (S : Finset (Link 4 n)) (ξ : Field n) : C(S→SU2,ℝ):=
  ⟨fun u=>integerEnergy j univ (Function.updateFinset ξ S u),
    (continuous_integerEnergy j univ).comp (WilsonPinnedIntegral.continuous_updateFinset ξ S)⟩

def referenceWeight {n : ℕ} (j : ℕ) (β : ℝ) (S : Finset (Link 4 n)) (ξ : Field n) : C(S→SU2,ℝ):=
  boltzmann β (regionalEnergy j S ξ)

lemma referenceWeight_pos {n : ℕ} (j : ℕ) (β : ℝ) (S : Finset (Link 4 n)) (ξ : Field n) (u : S→SU2) :
    0<referenceWeight j β S ξ u:=Real.exp_pos _

theorem reference_ratio_le {n : ℕ} (j : ℕ) {β : ℝ} (hβ : 0≤β)
    (S : Finset (Link 4 n)) (ξ ζ : Field n) {R : ℝ}
    (hnear : ∀e∈S,∀k,k∉S→dist e k≤R→ξ k=ζ k) (u : S→SU2) :
    ratio volume (referenceWeight j β S ζ) (referenceWeight j β S ξ)
      (referenceWeight_pos j β S ζ) u≤
        Real.exp (β*(4*Real.exp (-boundaryRate*R)*boundaryBudget*(S.card:ℝ))) := by
  exact ratio_le_of_energy_oscillation volume (regionalEnergy j S ξ) (regionalEnergy j S ζ) hβ
    (fun u v=>integerEnergy_rectangle j S ξ ζ u v hnear) u

theorem reference_expectation_le {n : ℕ} (j : ℕ) {β : ℝ} (hβ : 0≤β)
    (S : Finset (Link 4 n)) (ξ ζ : Field n) {R : ℝ}
    (hnear : ∀e∈S,∀k,k∉S→dist e k≤R→ξ k=ζ k)
    (F : C(S→SU2,ℝ)) (hF : ∀u,0≤F u) :
    expectation volume (referenceWeight j β S ξ) F≤
      Real.exp (β*(4*Real.exp (-boundaryRate*R)*boundaryBudget*(S.card:ℝ)))*
        expectation volume (referenceWeight j β S ζ) F :=
  expectation_le_of_ratio volume _ _ F (referenceWeight_pos j β S ζ) (referenceWeight_pos j β S ξ)
    (reference_ratio_le j hβ S ξ ζ hnear) hF

def boundaryBuffer (β : ℝ) : ℝ:=Real.log (1+4*boundaryBudget*β)/boundaryRate

lemma boundaryBuffer_nonneg {β : ℝ} (hβ : 0≤β) : 0≤boundaryBuffer β := by
  unfold boundaryBuffer
  apply div_nonneg _ boundaryRate_pos.le
  apply Real.log_nonneg
  nlinarith only [mul_nonneg boundaryBudget_pos.le hβ]

lemma boundaryBuffer_payment {β : ℝ} (hβ : 0≤β) :
    β*(4*Real.exp (-boundaryRate*boundaryBuffer β)*boundaryBudget)≤1 := by
  have hp : 0<1+4*boundaryBudget*β:=by nlinarith only [mul_nonneg boundaryBudget_pos.le hβ]
  have he : -boundaryRate*boundaryBuffer β= -Real.log (1+4*boundaryBudget*β):=by
    unfold boundaryBuffer
    field_simp [boundaryRate_pos.ne']
  rw [he,Real.exp_neg,Real.exp_log hp]
  have h : β*(4*(1+4*boundaryBudget*β)⁻¹*boundaryBudget)=
      (4*boundaryBudget*β)/(1+4*boundaryBudget*β):=by ring
  rw [h]
  apply (div_le_one hp).mpr
  linarith

theorem reference_ratio_buffer {n : ℕ} (j : ℕ) {β : ℝ} (hβ : 0≤β)
    (S : Finset (Link 4 n)) (ξ ζ : Field n)
    (hnear : ∀e∈S,∀k,k∉S→dist e k≤boundaryBuffer β→ξ k=ζ k) (u : S→SU2) :
    ratio volume (referenceWeight j β S ζ) (referenceWeight j β S ξ)
      (referenceWeight_pos j β S ζ) u≤Real.exp (S.card:ℝ) := by
  apply (reference_ratio_le j hβ S ξ ζ hnear u).trans
  apply Real.exp_le_exp.mpr
  have hh:=mul_le_mul_of_nonneg_right (boundaryBuffer_payment hβ) (Nat.cast_nonneg S.card : (0:ℝ)≤S.card)
  nlinarith only [hh]

lemma boundaryBuffer_logarithmic {β : ℝ} (hβ : 1≤β) :
    boundaryBuffer β≤(Real.log (1+4*boundaryBudget)+Real.log β)/boundaryRate := by
  have hB : 0<1+4*boundaryBudget:=by linarith only [boundaryBudget_pos]
  have hb : 0<β:=lt_of_lt_of_le zero_lt_one hβ
  unfold boundaryBuffer
  apply div_le_div_of_nonneg_right _ boundaryRate_pos.le
  rw [←Real.log_mul hB.ne' hb.ne']
  apply Real.log_le_log (by nlinarith only [mul_nonneg boundaryBudget_pos.le hb.le])
  nlinarith only [hβ]


open SU2WilsonAveragedKernel WilsonKernelCompletion

def kernelCost (n : ℕ) (s : ℝ) (V : Field n) (U : Field (doubleIndex n)) : ℝ :=
  ∑l : Link 4 n,-Real.log (rho s (mean U l) (V l))

/-- The actual normalized kernel cancels from a remote exterior increment. -/
lemma kernelCost_rectangle (n : ℕ) (s : ℝ) (V : Field n)
    (S : Finset (Link 4 (doubleIndex n))) (ξ ζ : Field (doubleIndex n))
    (u v : S→SU2) {R : ℝ} (hR : 12≤R)
    (hnear : ∀e∈S,∀k,k∉S→dist e k≤R→ξ k=ζ k) :
    rectangle (kernelCost n s V) S ξ ζ u v=0 := by
  change rectangle (fun U=>∑l : Link 4 n,-Real.log (rho s (mean U l) (V l))) S ξ ζ u v=0
  rw [rectangle_sum]
  apply sum_eq_zero
  intro l _
  let D:=pathSupport n l
  have hd : ∀A B : Field (doubleIndex n),(∀e∈D,A e=B e)→
      -Real.log (rho s (mean A l) (V l))= -Real.log (rho s (mean B l) (V l)) := by
    intro A B h
    have hm : mean A l=mean B l := by
      unfold mean
      apply congrArg (fun q : ℍ=>(1/16:ℝ) • q)
      apply sum_congr rfl
      intro b _
      exact pathSupport_depends n l A B h b
    rw [hm]
  by_cases hi : ∃e∈S,e∈D
  · obtain ⟨e,he,heD⟩:=hi
    apply rectangle_zero_near D S _ hd ξ ζ u v hnear
    intro k hk _
    refine ⟨e,he,?_⟩
    have h1:=pathSupport_anchor_dist_le n l e heD
    have h2:=pathSupport_anchor_dist_le n l k hk
    have h3:=dist_triangle e ((doubleSite l.1,0):Link 4 (doubleIndex n)) k
    rw [dist_comm ((doubleSite l.1,0):Link 4 (doubleIndex n)) k] at h3
    linarith
  · exact rectangle_zero_disjoint D S _ hd (by simpa only [not_exists,not_and] using hi) ξ ζ u v

lemma exp_neg_kernelCost (n : ℕ) (s : ℝ) (V : Field n) (U : Field (doubleIndex n)) :
    Real.exp (-kernelCost n s V U)=density n s (V,U) := by
  simp only [kernelCost,←sum_neg_distrib,neg_neg,Real.exp_sum,
    Real.exp_log (rho_pos _ _ _),SU2WilsonAveragedBlock.density,ContinuousMap.coe_mk]


@[fun_prop] lemma continuous_kernelCost (n : ℕ) (s : ℝ) (V : Field n) :
    Continuous (kernelCost n s V) := by
  unfold kernelCost
  apply continuous_finsetSum
  intro l _
  apply Continuous.neg
  apply Continuous.log
  · have hp : Continuous (fun U : Field (doubleIndex n) => ((s, mean U l), V l)) :=
      (continuous_const.prodMk (continuous_mean l)).prodMk continuous_const
    have h := continuous_rho.comp hp
    exact h
  · intro U
    exact (rho_pos s (mean U l) (V l)).ne'

def conditionalEnergy (n j : ℕ) (β s : ℝ) (V : Field n)
    (S : Finset (Link 4 (doubleIndex n))) (ξ : Field (doubleIndex n)) : C(S→SU2,ℝ) :=
  ⟨fun u=>β*integerEnergy j univ (Function.updateFinset ξ S u)+
    kernelCost n s V (Function.updateFinset ξ S u),by
      exact ((continuous_integerEnergy j univ).const_mul β |>.add (continuous_kernelCost n s V)).comp
        (WilsonPinnedIntegral.continuous_updateFinset ξ S)⟩

def conditionalWeight (n j : ℕ) (β s : ℝ) (V : Field n)
    (S : Finset (Link 4 (doubleIndex n))) (ξ : Field (doubleIndex n)) : C(S→SU2,ℝ) :=
  boltzmann 1 (conditionalEnergy n j β s V S ξ)

lemma conditionalWeight_pos (n j : ℕ) (β s : ℝ) (V : Field n)
    (S : Finset (Link 4 (doubleIndex n))) (ξ : Field (doubleIndex n)) (u : S→SU2) :
    0<conditionalWeight n j β s V S ξ u:=Real.exp_pos _

/-- Identification with the completed reference times the implementing kernel. -/
lemma conditionalWeight_eq (n j : ℕ) (β s : ℝ) (V : Field n)
    (S : Finset (Link 4 (doubleIndex n))) (ξ : Field (doubleIndex n)) (u : S→SU2) :
    conditionalWeight n j β s V S ξ u=
      referenceWeight j β S ξ u*density n s (V,Function.updateFinset ξ S u) := by
  change Real.exp (-1*(β*integerEnergy j univ (Function.updateFinset ξ S u)+
      kernelCost n s V (Function.updateFinset ξ S u)))=Real.exp _*_
  rw [show -1*(β*integerEnergy j univ (Function.updateFinset ξ S u)+
      kernelCost n s V (Function.updateFinset ξ S u))=
    -β*integerEnergy j univ (Function.updateFinset ξ S u)+
      -kernelCost n s V (Function.updateFinset ξ S u) by ring,Real.exp_add,exp_neg_kernelCost]
  rfl

/-- Exact reference conditional laws with the actual kernel and both normalizers. -/
theorem conditional_ratio_le (n j : ℕ) {β : ℝ} (hβ : 0≤β) (s : ℝ) (V : Field n)
    (S : Finset (Link 4 (doubleIndex n))) (ξ ζ : Field (doubleIndex n)) {R : ℝ} (hR : 12≤R)
    (hnear : ∀e∈S,∀k,k∉S→dist e k≤R→ξ k=ζ k) (u : S→SU2) :
    ratio volume (conditionalWeight n j β s V S ζ) (conditionalWeight n j β s V S ξ)
      (conditionalWeight_pos n j β s V S ζ) u≤
        Real.exp (β*(4*Real.exp (-boundaryRate*R)*boundaryBudget*(S.card:ℝ))) := by
  have hosc (u v : S→SU2) :
      |conditionalEnergy n j β s V S ξ u-conditionalEnergy n j β s V S ξ v-
        conditionalEnergy n j β s V S ζ u+conditionalEnergy n j β s V S ζ v|≤
          β*(4*Real.exp (-boundaryRate*R)*boundaryBudget*(S.card:ℝ)) := by
    have hk:=kernelCost_rectangle n s V S ξ ζ u v hR hnear
    have he:=integerEnergy_rectangle j S ξ ζ u v hnear
    have hi : conditionalEnergy n j β s V S ξ u-conditionalEnergy n j β s V S ξ v-
        conditionalEnergy n j β s V S ζ u+conditionalEnergy n j β s V S ζ v=
          β*rectangle (integerEnergy j univ) S ξ ζ u v := by
      dsimp only [conditionalEnergy,ContinuousMap.coe_mk,rectangle] at hk ⊢
      nlinarith only [hk]
    rw [hi,abs_mul,abs_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left he hβ
  simpa only [conditionalWeight,one_mul] using ratio_le_of_energy_oscillation volume
    (conditionalEnergy n j β s V S ξ) (conditionalEnergy n j β s V S ζ)
    (β:=1) (by norm_num) hosc u

theorem conditional_expectation_le (n j : ℕ) {β : ℝ} (hβ : 0≤β) (s : ℝ) (V : Field n)
    (S : Finset (Link 4 (doubleIndex n))) (ξ ζ : Field (doubleIndex n)) {R : ℝ} (hR : 12≤R)
    (hnear : ∀e∈S,∀k,k∉S→dist e k≤R→ξ k=ζ k)
    (F : C(S→SU2,ℝ)) (hF : ∀u,0≤F u) :
    expectation volume (conditionalWeight n j β s V S ξ) F≤
      Real.exp (β*(4*Real.exp (-boundaryRate*R)*boundaryBudget*(S.card:ℝ)))*
        expectation volume (conditionalWeight n j β s V S ζ) F :=
  expectation_le_of_ratio volume _ _ F (conditionalWeight_pos n j β s V S ζ)
    (conditionalWeight_pos n j β s V S ξ) (conditional_ratio_le n j hβ s V S ξ ζ hR hnear) hF

def conditionalBuffer (β : ℝ) : ℝ:=max 12 (boundaryBuffer β)

lemma conditionalBuffer_payment {β : ℝ} (hβ : 0≤β) :
    β*(4*Real.exp (-boundaryRate*conditionalBuffer β)*boundaryBudget)≤1 := by
  apply le_trans _ (boundaryBuffer_payment hβ)
  apply mul_le_mul_of_nonneg_left _ hβ
  apply mul_le_mul_of_nonneg_right _ boundaryBudget_pos.le
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤4)
  apply Real.exp_le_exp.mpr
  have h : boundaryBuffer β≤conditionalBuffer β:=le_max_right _ _
  nlinarith only [mul_le_mul_of_nonneg_left h boundaryRate_pos.le]

theorem conditional_ratio_buffer (n j : ℕ) {β : ℝ} (hβ : 0≤β) (s : ℝ) (V : Field n)
    (S : Finset (Link 4 (doubleIndex n))) (ξ ζ : Field (doubleIndex n))
    (hnear : ∀e∈S,∀k,k∉S→dist e k≤conditionalBuffer β→ξ k=ζ k) (u : S→SU2) :
    ratio volume (conditionalWeight n j β s V S ζ) (conditionalWeight n j β s V S ξ)
      (conditionalWeight_pos n j β s V S ζ) u≤Real.exp (S.card:ℝ) := by
  apply (conditional_ratio_le n j hβ s V S ξ ζ (le_max_left _ _) hnear u).trans
  apply Real.exp_le_exp.mpr
  have hh:=mul_le_mul_of_nonneg_right (conditionalBuffer_payment hβ) (Nat.cast_nonneg S.card : (0:ℝ)≤S.card)
  dsimp only [conditionalBuffer] at hh
  nlinarith only [hh]


lemma card_ballFamily_polynomial {n : ℕ} {R : ℝ} (hR : 0≤R) (S : Finset (Link 4 n)) :
    ((WilsonPatchGeometry.ballFamily R S).card:ℝ)≤
      (S.card:ℝ)*(Real.exp 1*4*(16*(R+1))^4) := by
  have hc : ((WilsonPatchGeometry.ballFamily R S).card:ℝ)≤
      ∑e∈S,((WilsonPatchGeometry.linkBall R e).card:ℝ):=by exact_mod_cast card_biUnion_le
  calc
    _≤∑e∈S,((WilsonPatchGeometry.linkBall R e).card:ℝ):=hc
    _≤∑_e∈S,Real.exp 1*4*(16*(R+1))^4:=sum_le_sum (fun e _=>by
      simpa only [Nat.cast_ofNat,show (4:ℝ)*4=16 by norm_num] using
        WilsonPatchGeometry.card_linkBall_polynomial_le (by decide : 0<4) hR e)
    _=_:=by simp

def bufferLogCoefficient : ℝ:=13+(Real.log (1+4*boundaryBudget)+1)/boundaryRate

lemma bufferLogCoefficient_pos : 0<bufferLogCoefficient := by
  have h : 0≤Real.log (1+4*boundaryBudget):=Real.log_nonneg (by linarith only [boundaryBudget_pos])
  unfold bufferLogCoefficient
  positivity [boundaryRate_pos]

lemma conditionalBuffer_logarithmic {β : ℝ} (hβ : 1≤β) :
    conditionalBuffer β+1≤bufferLogCoefficient*(1+Real.log β) := by
  have hb:=Real.log_nonneg hβ
  have hL : 0≤Real.log (1+4*boundaryBudget):=Real.log_nonneg (by linarith only [boundaryBudget_pos])
  have hη:=boundaryRate_pos
  have h1:=boundaryBuffer_logarithmic hβ
  have h2 : conditionalBuffer β≤12+boundaryBuffer β:=
    max_le (by linarith only [boundaryBuffer_nonneg (by linarith : 0≤β)]) (by linarith)
  have hd : 0≤(Real.log (1+4*boundaryBudget)+1)/boundaryRate:=by positivity
  have hx := div_le_div_of_nonneg_right (show
    Real.log (1+4*boundaryBudget)+Real.log β≤
      (Real.log (1+4*boundaryBudget)+1)*(1+Real.log β) by
        nlinarith only [mul_nonneg hL hb]) hη.le
  have hx' : (Real.log (1+4*boundaryBudget)+Real.log β)/boundaryRate≤
      ((Real.log (1+4*boundaryBudget)+1)/boundaryRate)*(1+Real.log β):=
    hx.trans_eq (by ring)
  unfold bufferLogCoefficient
  nlinarith only [h1,h2,hx',hb]


def bufferVolumeCoefficient : ℝ:=Real.exp 1*4*(16*bufferLogCoefficient)^4

/-- Four-dimensional logarithmic collar growth, uniform in torus volume. -/
lemma card_conditionalBuffer {n : ℕ} {β : ℝ} (hβ : 1≤β) (S : Finset (Link 4 n)) :
    ((WilsonPatchGeometry.ballFamily (conditionalBuffer β) S).card:ℝ)≤
      bufferVolumeCoefficient*(S.card:ℝ)*(1+Real.log β)^4 := by
  have hR : 0≤conditionalBuffer β:=le_trans (by norm_num) (le_max_left _ _)
  have hp:=pow_le_pow_left₀ (by positivity : (0:ℝ)≤16*(conditionalBuffer β+1))
    (mul_le_mul_of_nonneg_left (conditionalBuffer_logarithmic hβ) (by norm_num : (0:ℝ)≤16)) 4
  calc
    _≤(S.card:ℝ)*(Real.exp 1*4*(16*(conditionalBuffer β+1))^4):=card_ballFamily_polynomial hR S
    _≤(S.card:ℝ)*(Real.exp 1*4*(16*(bufferLogCoefficient*(1+Real.log β)))^4):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity)) (Nat.cast_nonneg S.card)
    _=_:=by unfold bufferVolumeCoefficient;ring

def collarExterior {n : ℕ} (R : ℝ) (S : Finset (Link 4 n)) (ξ : Field n) : Field n :=
  fun k=>if k∈WilsonPatchGeometry.ballFamily R S then ξ k else 1

lemma collarExterior_agrees {n : ℕ} (R : ℝ) (S : Finset (Link 4 n)) (ξ : Field n)
    (e : Link 4 n) (he : e∈S) (k : Link 4 n) (_hk : k∉S) (hd : dist e k≤R) :
    ξ k=collarExterior R S ξ k := by
  have hk : k∈WilsonPatchGeometry.ballFamily R S:=mem_biUnion.mpr
    ⟨e,he,WilsonPatchGeometry.mem_linkBall.mpr hd⟩
  simp only [collarExterior,ite_eq_left hk]

/-- Remote exterior values can be set to the identity at an explicit local cost. -/
theorem conditional_collar_expectation (n j : ℕ) {β : ℝ} (hβ : 0≤β) (s : ℝ) (V : Field n)
    (S : Finset (Link 4 (doubleIndex n))) (ξ : Field (doubleIndex n))
    (F : C(S→SU2,ℝ)) (hF : ∀u,0≤F u) :
    expectation volume (conditionalWeight n j β s V S ξ) F≤
      Real.exp (S.card:ℝ)*expectation volume
        (conditionalWeight n j β s V S (collarExterior (conditionalBuffer β) S ξ)) F :=
  expectation_le_of_ratio volume _ _ F
    (conditionalWeight_pos n j β s V S (collarExterior (conditionalBuffer β) S ξ))
    (conditionalWeight_pos n j β s V S ξ)
    (conditional_ratio_buffer n j hβ s V S ξ _ (collarExterior_agrees _ _ _)) hF

end Mettapedia.QuantumTheory.YangMills.WilsonReferenceBoundaryLocality
