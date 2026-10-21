import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSmallFieldVariance
import Mathlib.Data.Finset.Sum
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedPressure

/-!
# Regional estimates for the actual averaged Wilson Haar law

The actual finest plaquettes and every normalized ordered-path kernel have
explicit supports in the independent rooted coordinates. Each factor uses
at most33 coordinates; each coordinate meets at most67 factors. The exact
interaction collar of any selected S has cardinality at most2212*card(S),
before volume and finite depth.

The regional law retains the full fixedWeight and its generated normalizer.
It equals the existing weightedProject kernel. Exterior fields matching on
the collar give exactly the same conditional law; remote fields may be
arbitrary, including zero path means. The previous nonlinear chart variance
therefore needs smallness only on that collar, rather than the whole exterior.

There is also a full selected-Haar large-deviation estimate. For alpha>0,
finite depth j+1 and delta>0, put c_j=fixedNoiseRate(alpha,j),
C_alpha=512+9alpha/2 and
 B=max(normalizerThreshold(alpha,1,j),
       correctionThreshold(2C_alpha,c_j*delta/4)).
These constants precede volume, every flat retained field, region and exterior.
For beta>=B, if every collar exterior potential is at most
 epsilon=c_j*delta/(17696*C_alpha),
then the probability that the selected potential sum is at least
 delta*card(S) is at most exp(-beta*c_j*delta*card(S)/2).
In particular this bounds the event that every selected coordinate is bad.
Selected coordinates use full Haar measure, without a chart restriction.
The all-flat classical upper coefficient C_alpha is independent of depth;
the lower rate c_j and coupling threshold retain their depth dependence.

The quiet collar threshold is proved strictly less than delta. Paying for
nonquiet collars and the intervening field regions remains necessary. No
single-threshold good/bad partition, full-law spatial covariance, signed
identity-relative entropy or uniform finite-temperature coercivity follows.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
noncomputable section
open Finset MeasureTheory
open scoped Classical Quaternion Topology
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRegional
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge MaxwellAveragedBlock
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel SU2WilsonAveragedBlock
open SU2WilsonAveragedPaths SU2WilsonAveragedClassical SU2WilsonAveragedHessian
open SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory SU2WilsonAveragedHaarHistory
open SU2WilsonAveragedLaplace SU2WilsonAveragedFixedRoot SU2WilsonAveragedFiniteEnergy
open SU2WilsonAveragedSmallFieldVariance SU2WilsonAveragedSmallFieldHessian
open WilsonLocalResponse WilsonPinnedIntegral WilsonBlockElimination

def rootLink (n : ℕ) (i : RootIndex n) : Link 4 (doubleIndex n):=
  blockIndexEquiv 4 n (match i with | .inl l=>.inl (.inr l) | .inr c=>.inr c.val)

lemma rootLink_injective (n : ℕ) : Function.Injective (rootLink n) := by
  intro i k h
  have hh:=(blockIndexEquiv 4 n).injective h
  cases i with
  | inl i=>cases k with
    | inl k=>exact congrArg Sum.inl (Sum.inr.inj (Sum.inl.inj hh))
    | inr k=>cases hh
  | inr i=>cases k with
    | inl k=>cases hh
    | inr k=>exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj hh))

def rootSupport (n : ℕ) (e : Link 4 (doubleIndex n)) : Finset (RootIndex n):=
  univ.filter (fun i=>rootLink n i=e)

lemma mem_rootSupport (n : ℕ) (e : Link 4 (doubleIndex n)) (i : RootIndex n) :
    i∈rootSupport n e ↔ rootLink n i=e:=by simp [rootSupport]

lemma card_rootSupport_le (n : ℕ) (e : Link 4 (doubleIndex n)) : (rootSupport n e).card≤1 := by
  apply Finset.card_le_one.mpr
  intro i hi k hk
  exact rootLink_injective n ((mem_rootSupport n e i).mp hi |>.trans ((mem_rootSupport n e k).mp hk).symm)

lemma rootedSection_depends (n : ℕ) (R : Field n) (e : Link 4 (doubleIndex n))
    (u v : RootConfig n) (h : ∀i∈rootSupport n e,u i=v i) :
    rootedSection n R u e=rootedSection n R v e := by
  obtain ⟨s,rfl⟩:=(blockIndexEquiv 4 n).surjective e
  rcases s with (l|l)|k
  · simp only [rootedSection,blockIndexEquiv_first,SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,
      SU2WilsonAssembly.ScaleTwo.chart_first,SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first]
  · have hi : (.inl l : RootIndex n)∈rootSupport n (blockIndexEquiv 4 n (.inl (.inr l))):=by
      rw [mem_rootSupport];rfl
    simp only [rootedSection,blockIndexEquiv_second,SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,
      SU2WilsonAssembly.ScaleTwo.chart_second,SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first,
      Pi.one_apply,inv_one,one_mul,Pi.mul_apply,h (.inl l) hi]
  · by_cases hk : IsTree k.val
    · simp only [rootedSection,blockIndexEquiv_unused,SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,
        SU2WilsonAssembly.ScaleTwo.chart_unused,SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_tree n (1,1) _ k hk]
    · have hi : (.inr ⟨k,hk⟩ : RootIndex n)∈rootSupport n (blockIndexEquiv 4 n (.inr k)):=by
        rw [mem_rootSupport];rfl
      simp only [rootedSection,blockIndexEquiv_unused,SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,
        SU2WilsonAssembly.ScaleTwo.chart_unused,SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_cotree n (1,1) _ k hk,
        Pi.mul_apply,h (.inr ⟨k,hk⟩) hi]

def meanEdges (n : ℕ) (l : Link 4 n) : Finset (Link 4 (doubleIndex n)):=
  (univ : Finset (Cell 4)).biUnion (fun ε=>{(cellPoint l.1 ε,l.2),(cellPoint l.1 ε+step l.2,l.2)})

lemma card_meanEdges_le (n : ℕ) (l : Link 4 n) : (meanEdges n l).card≤32 := by
  exact (card_biUnion_le_card_mul _ _ 2 (fun _ _=>card_insert_le _ _ |>.trans
    (by simp))).trans (by simp [Cell])

def meanSupport (n : ℕ) (l : Link 4 n) : Finset (RootIndex n):=
  (meanEdges n l).biUnion (rootSupport n)

lemma card_meanSupport_le (n : ℕ) (l : Link 4 n) : (meanSupport n l).card≤32 := by
  exact (card_biUnion_le_card_mul _ _ 1 (fun e _=>card_rootSupport_le n e)).trans
    (by simpa only [mul_one] using card_meanEdges_le n l)

lemma mean_rootedSection_depends (n : ℕ) (R : Field n) (l : Link 4 n)
    (u v : RootConfig n) (h : ∀i∈meanSupport n l,u i=v i) :
    mean (rootedSection n R u) l=mean (rootedSection n R v) l := by
  have he (e : Link 4 (doubleIndex n)) (he : e∈meanEdges n l) :
      rootedSection n R u e=rootedSection n R v e:=by
    apply rootedSection_depends
    intro i hi
    exact h i (mem_biUnion.mpr ⟨e,he,hi⟩)
  have hg (w : RootConfig n) : gaugeFix (rootedSection n R w)=rootedSection n R w:=
    SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField n _ _
  unfold mean
  apply congrArg (fun q : ℍ=>(1/16:ℝ) • q)
  apply sum_congr rfl
  intro ε _
  apply congrArg quaternion
  rw [path_eq_gaugeFix_pair,path_eq_gaugeFix_pair,hg u,hg v]
  exact congrArg₂ (fun a b : SU2=>a*b)
    (he _ (mem_biUnion.mpr ⟨ε,mem_univ _,by simp⟩))
    (he _ (mem_biUnion.mpr ⟨ε,mem_univ _,by simp⟩))

/-- Each actual physical link depends on at most one free coordinate. -/
def finestSupport (n : ℕ) : (j : ℕ) → Link 4 (scaleIndex n (j+1)) → Finset (NoiseIndex n j)
  | 0,e=>rootSupport n e
  | j+1,e=>(∅ : Finset (NoiseIndex n j)).disjSum (rootSupport (scaleIndex n (j+1)) e)

lemma card_finestSupport_le (n j : ℕ) (e : Link 4 (scaleIndex n (j+1))) :
    (finestSupport n j e).card≤1 := by
  cases j with
  | zero=>exact card_rootSupport_le n e
  | succ j=>
    have he : (finestSupport n (j+1) e).card=(∅ : Finset (NoiseIndex n j)).card+
        (rootSupport (scaleIndex n (j+1)) e).card:=Finset.card_disjSum _ _
    rw [he,card_empty,Nat.zero_add]
    exact card_rootSupport_le (scaleIndex n (j+1)) e

lemma finestField_fixed_depends (n j : ℕ) (V : Field n)
    (e : Link 4 (scaleIndex n (j+1))) (u v : NoiseConfig n j)
    (h : ∀i∈finestSupport n j e,u i=v i) :
    finestField n j (fixedRootMap n j V u) e=finestField n j (fixedRootMap n j V v) e := by
  cases j with
  | zero=>exact rootedSection_depends n V e u v h
  | succ j=>
    refine rootedSection_depends (scaleIndex n (j+1)) (referenceFamily n V (j+1)) e
      (fun i=>u (.inr i)) (fun i=>v (.inr i)) ?_
    intro i hi
    exact h (.inr i) (Finset.inr_mem_disjSum.mpr hi)

/-- One relative normalized-kernel factor at every eliminated level. -/
abbrev KernelIndex (n : ℕ) : ℕ → Type
  | 0=>Link 4 n
  | j+1=>KernelIndex n j ⊕ Link 4 (scaleIndex n (j+1))
instance kernelIndexFintype (n : ℕ) : (j : ℕ) → Fintype (KernelIndex n j)
  | 0=>inferInstanceAs (Fintype (Link 4 n))
  | j+1=>letI:=kernelIndexFintype n j;inferInstanceAs (Fintype (KernelIndex n j ⊕ Link 4 (scaleIndex n (j+1))))
instance kernelIndexDecidableEq (n : ℕ) (j : ℕ) : DecidableEq (KernelIndex n j):=Classical.decEq _

def kernelFactor (n : ℕ) (s : ℝ) : (j : ℕ) → Field n → KernelIndex n j → NoiseConfig n j → ℝ
  | 0,V,l,u=>relativeKernelCost s (mean (rootedSection n V u) l) (V l)
  | j+1,V,.inl k,u=>kernelFactor n s j V k (fun i=>u (.inl i))
  | j+1,V,.inr l,u=>relativeKernelCost s
      (mean (rootedSection (scaleIndex n (j+1)) (referenceFamily n V (j+1)) (fun i=>u (.inr i))) l)
      (finestField n j (fixedRootMap n j V (fun i=>u (.inl i))) l)

def kernelSupport (n : ℕ) : (j : ℕ) → KernelIndex n j → Finset (NoiseIndex n j)
  | 0,l=>meanSupport n l
  | j+1,.inl k=>(kernelSupport n j k).disjSum (∅ : Finset (RootIndex (scaleIndex n (j+1))))
  | j+1,.inr l=>(finestSupport n j l).disjSum (meanSupport (scaleIndex n (j+1)) l)

lemma card_kernelSupport_le (n : ℕ) : ∀j (k : KernelIndex n j),(kernelSupport n j k).card≤33 := by
  intro j
  induction j with
  | zero=>intro k;exact (card_meanSupport_le n k).trans (by norm_num)
  | succ j ih=>
    intro k
    cases k with
    | inl k=>
      have he : (kernelSupport n (j+1) (.inl k)).card=(kernelSupport n j k).card+
          (∅ : Finset (RootIndex (scaleIndex n (j+1)))).card:=Finset.card_disjSum _ _
      rw [he,card_empty,Nat.add_zero]
      exact ih k
    | inr l=>
      dsimp only [kernelSupport]
      rw [card_disjSum]
      exact Nat.add_le_add (card_finestSupport_le n j l) (card_meanSupport_le (scaleIndex n (j+1)) l)

lemma kernelFactor_depends (n : ℕ) (s : ℝ) : ∀j (V : Field n) (k : KernelIndex n j),
    DependsOn (kernelSupport n j k) (kernelFactor n s j V k) := by
  intro j
  induction j with
  | zero=>
    intro V l u v h
    dsimp only [kernelFactor]
    rw [mean_rootedSection_depends n V l u v h]
  | succ j ih=>
    intro V k u v h
    cases k with
    | inl k=>
      apply ih V k
      intro i hi
      exact h (.inl i) (Finset.inl_mem_disjSum.mpr hi)
    | inr l=>
      dsimp only [kernelSupport] at h
      have hm:=mean_rootedSection_depends (scaleIndex n (j+1)) (referenceFamily n V (j+1)) l
        (fun i=>u (.inr i)) (fun i=>v (.inr i)) (fun i hi=>h (.inr i)
          (Finset.inr_mem_disjSum.mpr hi))
      have hp:=finestField_fixed_depends n j V l
        (fun i=>u (.inl i)) (fun i=>v (.inl i)) (fun i hi=>h (.inl i)
          (Finset.inl_mem_disjSum.mpr hi))
      dsimp only [kernelFactor]
      rw [hm,hp]

lemma kernelFactor_sum_succ (n j : ℕ) (s : ℝ) (V : Field n) (u : NoiseConfig n (j+1)) :
    (∑k : KernelIndex n (j+1),kernelFactor n s (j+1) V k u)=
      (∑k : KernelIndex n j,kernelFactor n s j V k (fun i=>u (.inl i)))+
        ∑l : Link 4 (scaleIndex n (j+1)),relativeKernelCost s
          (mean (rootedSection (scaleIndex n (j+1)) (referenceFamily n V (j+1)) (fun i=>u (.inr i))) l)
          (finestField n j (fixedRootMap n j V (fun i=>u (.inl i))) l) := by
  change (∑k : KernelIndex n j ⊕ Link 4 (scaleIndex n (j+1)),kernelFactor n s (j+1) V k u)=_
  rw [Fintype.sum_sum_type]
  rfl

lemma fixedCost_eq_factors (n : ℕ) (β α : ℝ) : ∀j (V : Field n) (u : NoiseConfig n j),
    fixedCost n j β α V u=β*SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1))
      (finestField n j (fixedRootMap n j V u))+∑k : KernelIndex n j,kernelFactor n (α*β) j V k u := by
  intro j
  induction j with
  | zero=>intro V u;exact historyCost_zero n β α V (rootedSection n V u)
  | succ j ih=>
    intro V u
    rw [kernelFactor_sum_succ]
    change historyCost n (j+1) β α (V,fixedRootMap n (j+1) V u)=_
    rw [historyCost_succ]
    change jointCost β α (finestField n j (fixedRootMap n j V (fun i=>u (.inl i))))
      (rootedSection (scaleIndex n (j+1)) (referenceFamily n V (j+1)) (fun i=>u (.inr i)))+
      fixedCost n j β α V (fun i=>u (.inl i))-_= _
    rw [ih]
    dsimp only [jointCost,finestField,fixedRootMap,scaleIndex]
    ring

lemma meanSupport_iff (n : ℕ) (l : Link 4 n) (i : RootIndex n) :
    i∈meanSupport n l ↔ rootLink n i∈meanEdges n l := by
  simp only [meanSupport,mem_biUnion,mem_rootSupport]
  constructor
  · rintro ⟨e,he,hi⟩
    simpa only [←hi] using he
  · intro h;exact ⟨rootLink n i,h,rfl⟩

lemma meanEdges_inverse (n : ℕ) (e : Link 4 (doubleIndex n)) (l : Link 4 n)
    (h : e∈meanEdges n l) :
    l∈({halfLink e,halfLink (e.1-step e.2,e.2)} : Finset (Link 4 n)) := by
  obtain ⟨ε,_,he⟩:=mem_biUnion.mp h
  have hh : e=(cellPoint l.1 ε,l.2) ∨ e=(cellPoint l.1 ε+step l.2,l.2):=by simpa only [mem_insert,mem_singleton] using he
  rcases hh with rfl|rfl
  · exact mem_insert.mpr (Or.inl (halfLink_cellPoint l.1 ε l.2).symm)
  · apply mem_insert.mpr
    right
    simpa only [Prod.fst,Prod.snd,add_sub_cancel_right,mem_singleton] using
      (halfLink_cellPoint l.1 ε l.2).symm

lemma mean_incidence_le (n : ℕ) (i : RootIndex n) :
    ((univ : Finset (Link 4 n)).filter (fun l=>i∈meanSupport n l)).card≤2 := by
  apply (card_le_card (show univ.filter (fun l=>i∈meanSupport n l)⊆
      ({halfLink (rootLink n i),halfLink ((rootLink n i).1-step (rootLink n i).2,(rootLink n i).2)} : Finset (Link 4 n)) from ?_)).trans
  · exact Finset.card_insert_le _ _ |>.trans (by simp)
  intro l hl
  exact meanEdges_inverse n (rootLink n i) l ((meanSupport_iff n l i).mp (mem_filter.mp hl).2)


lemma finestSupport_mem_inl (n j : ℕ) (i : NoiseIndex n j) (e : Link 4 (scaleIndex n (j+1+1))) :
    (.inl i : NoiseIndex n (j+1))∈finestSupport n (j+1) e ↔ False := by
  exact (Finset.inl_mem_disjSum).trans (by simp)

lemma finestSupport_mem_inr (n j : ℕ) (i : RootIndex (scaleIndex n (j+1)))
    (e : Link 4 (scaleIndex n (j+1+1))) :
    (.inr i : NoiseIndex n (j+1))∈finestSupport n (j+1) e ↔ rootLink (scaleIndex n (j+1)) i=e :=
  Finset.inr_mem_disjSum.trans (mem_rootSupport (scaleIndex n (j+1)) e i)

lemma kernelSupport_mem_ll (n j : ℕ) (i : NoiseIndex n j) (k : KernelIndex n j) :
    (.inl i : NoiseIndex n (j+1))∈kernelSupport n (j+1) (.inl k) ↔ i∈kernelSupport n j k:=
  Finset.inl_mem_disjSum
lemma kernelSupport_mem_rl (n j : ℕ) (i : RootIndex (scaleIndex n (j+1))) (k : KernelIndex n j) :
    (.inr i : NoiseIndex n (j+1))∈kernelSupport n (j+1) (.inl k) ↔ False := by
  exact Finset.inr_mem_disjSum.trans (by simp)
lemma kernelSupport_mem_lr (n j : ℕ) (i : NoiseIndex n j) (l : Link 4 (scaleIndex n (j+1))) :
    (.inl i : NoiseIndex n (j+1))∈kernelSupport n (j+1) (.inr l) ↔ i∈finestSupport n j l:=
  Finset.inl_mem_disjSum
lemma kernelSupport_mem_rr (n j : ℕ) (i : RootIndex (scaleIndex n (j+1))) (l : Link 4 (scaleIndex n (j+1))) :
    (.inr i : NoiseIndex n (j+1))∈kernelSupport n (j+1) (.inr l) ↔ i∈meanSupport (scaleIndex n (j+1)) l:=
  Finset.inr_mem_disjSum

lemma finest_incidence_le (n j : ℕ) (i : NoiseIndex n j) :
    ((univ : Finset (Link 4 (scaleIndex n (j+1)))).filter (fun e=>i∈finestSupport n j e)).card≤1 := by
  apply Finset.card_le_one.mpr
  intro e he f hf
  have he':= (mem_filter.mp he).2
  have hf':= (mem_filter.mp hf).2
  cases j with
  | zero=>
    exact ((mem_rootSupport n e i).mp he').symm.trans ((mem_rootSupport n f i).mp hf')
  | succ j=>cases i with
    | inl i=>exact False.elim ((finestSupport_mem_inl n j i e).mp he')
    | inr i=>
      exact ((finestSupport_mem_inr n j i e).mp he').symm.trans ((finestSupport_mem_inr n j i f).mp hf')

lemma finest_incidence_inl (n j : ℕ) (i : NoiseIndex n j) :
    ((univ : Finset (Link 4 (scaleIndex n (j+1+1)))).filter
      (fun e=>(.inl i : NoiseIndex n (j+1))∈finestSupport n (j+1) e)).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  exact (finestSupport_mem_inl n j i e).mp (mem_filter.mp he).2

lemma kernel_incidence_zero (n : ℕ) (i : RootIndex n) :
    ((univ : Finset (KernelIndex n 0)).filter (fun k=>i∈kernelSupport n 0 k)).card≤2 := by
  let T : Finset (KernelIndex n 0):=(univ : Finset (Link 4 n)).filter (fun l=>i∈meanSupport n l)
  have hs : univ.filter (fun k : KernelIndex n 0=>i∈kernelSupport n 0 k)⊆T:=by
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2⟩
  exact (card_le_card hs).trans (mean_incidence_le n i)

lemma kernel_incidence_inl (n j : ℕ) (i : NoiseIndex n j) :
    ((univ : Finset (KernelIndex n (j+1))).filter (fun k=>(.inl i : NoiseIndex n (j+1))∈kernelSupport n (j+1) k)).card≤
      ((univ : Finset (KernelIndex n j)).filter (fun k=>i∈kernelSupport n j k)).card+
        ((univ : Finset (Link 4 (scaleIndex n (j+1)))).filter (fun e=>i∈finestSupport n j e)).card := by
  let A:=(univ : Finset (KernelIndex n j)).filter (fun k=>i∈kernelSupport n j k)
  let B:=(univ : Finset (Link 4 (scaleIndex n (j+1)))).filter (fun e=>i∈finestSupport n j e)
  let T : Finset (KernelIndex n (j+1)):=A.disjSum B
  have hs : univ.filter (fun k : KernelIndex n (j+1)=>(.inl i : NoiseIndex n (j+1))∈kernelSupport n (j+1) k)⊆T:=by
    intro k hk
    cases k with
    | inl k=>exact Finset.inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,(kernelSupport_mem_ll n j i k).mp (mem_filter.mp hk).2⟩)
    | inr l=>exact Finset.inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,(kernelSupport_mem_lr n j i l).mp (mem_filter.mp hk).2⟩)
  exact (card_le_card hs).trans_eq (Finset.card_disjSum A B)

lemma kernel_incidence_inr (n j : ℕ) (i : RootIndex (scaleIndex n (j+1))) :
    ((univ : Finset (KernelIndex n (j+1))).filter (fun k=>(.inr i : NoiseIndex n (j+1))∈kernelSupport n (j+1) k)).card≤2 := by
  let B:=(univ : Finset (Link 4 (scaleIndex n (j+1)))).filter (fun l=>i∈meanSupport (scaleIndex n (j+1)) l)
  let T : Finset (KernelIndex n (j+1)):=(∅ : Finset (KernelIndex n j)).disjSum B
  have hs : univ.filter (fun k : KernelIndex n (j+1)=>(.inr i : NoiseIndex n (j+1))∈kernelSupport n (j+1) k)⊆T:=by
    intro k hk
    cases k with
    | inl k=>exact False.elim ((kernelSupport_mem_rl n j i k).mp (mem_filter.mp hk).2)
    | inr l=>exact Finset.inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,(kernelSupport_mem_rr n j i l).mp (mem_filter.mp hk).2⟩)
  have hc : T.card=(∅ : Finset (KernelIndex n j)).card+B.card:=Finset.card_disjSum _ _
  exact (card_le_card hs).trans (hc.le.trans (by simpa only [card_empty,Nat.zero_add] using mean_incidence_le (scaleIndex n (j+1)) i))

lemma kernel_finest_incidence_le (n : ℕ) : ∀j (i : NoiseIndex n j),
    ((univ : Finset (KernelIndex n j)).filter (fun k=>i∈kernelSupport n j k)).card+
      ((univ : Finset (Link 4 (scaleIndex n (j+1)))).filter (fun e=>i∈finestSupport n j e)).card≤3 := by
  intro j
  induction j with
  | zero=>intro i;exact Nat.add_le_add (kernel_incidence_zero n i) (finest_incidence_le n 0 i)
  | succ j ih=>
    intro i
    cases i with
    | inl i=>rw [finest_incidence_inl,Nat.add_zero];exact (kernel_incidence_inl n j i).trans (ih i)
    | inr i=>exact Nat.add_le_add (kernel_incidence_inr n j i) (finest_incidence_le n (j+1) (.inr i))

def fineSupport (n j : ℕ) (p : Plaquette 4 (scaleIndex n (j+1))) : Finset (NoiseIndex n j):=
  (support p).biUnion (finestSupport n j)

lemma card_fineSupport_le (n j : ℕ) (p : Plaquette 4 (scaleIndex n (j+1))) : (fineSupport n j p).card≤4 := by
  exact (card_biUnion_le_card_mul _ _ 1 (fun e _=>card_finestSupport_le n j e)).trans
    (by simpa only [mul_one] using card_support_le p)

lemma finePlaquette_depends (n j : ℕ) (V : Field n) (p : Plaquette 4 (scaleIndex n (j+1))) :
    DependsOn (fineSupport n j p) (groupFinePlaquetteMark n j V p) := by
  intro u v h
  have he (i : Fin 4) := finestField_fixed_depends n j V (linkAt p i) u v (by
    intro k hk
    exact h k (mem_biUnion.mpr ⟨linkAt p i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,hk⟩))
  simp only [groupFinePlaquetteMark,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
  change SU2WilsonBlockIntegration.potential (holonomy (fun i=>finestField n j (fixedRootMap n j V u) (linkAt p i)))=
    SU2WilsonBlockIntegration.potential (holonomy (fun i=>finestField n j (fixedRootMap n j V v) (linkAt p i)))
  exact congrArg (fun f : Fin 4 → SU2=>SU2WilsonBlockIntegration.potential (holonomy f)) (funext he)

abbrev FactorIndex (n j : ℕ):=Plaquette 4 (scaleIndex n (j+1)) ⊕ KernelIndex n j

def factorSupport (n j : ℕ) : FactorIndex n j → Finset (NoiseIndex n j)
  | .inl p=>fineSupport n j p
  | .inr k=>kernelSupport n j k

def factorValue (n j : ℕ) (β α : ℝ) (V : Field n) : FactorIndex n j → NoiseConfig n j → ℝ
  | .inl p,u=>β*groupFinePlaquetteMark n j V p u
  | .inr k,u=>kernelFactor n (α*β) j V k u

lemma factorValue_depends (n j : ℕ) (β α : ℝ) (V : Field n) (f : FactorIndex n j) :
    DependsOn (factorSupport n j f) (factorValue n j β α V f) := by
  cases f with
  | inl p=>intro u v h;exact congrArg (fun x : ℝ=>β*x) (finePlaquette_depends n j V p u v h)
  | inr k=>exact kernelFactor_depends n (α*β) j V k

lemma card_factorSupport_le (n j : ℕ) (f : FactorIndex n j) : (factorSupport n j f).card≤33 := by
  cases f with
  | inl p=>exact (card_fineSupport_le n j p).trans (by norm_num)
  | inr k=>exact card_kernelSupport_le n j k

lemma fixedCost_eq_sum_factorValue (n j : ℕ) (β α : ℝ) (V : Field n) (u : NoiseConfig n j) :
    fixedCost n j β α V u=∑f : FactorIndex n j,factorValue n j β α V f u := by
  rw [fixedCost_eq_factors,Fintype.sum_sum_type]
  simp only [factorValue]
  rw [←mul_sum,SU2WilsonAssembly.ScaleTwo.totalAction_apply]
  simp only [groupFinePlaquetteMark,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]


lemma fine_incidence_le (n j : ℕ) (i : NoiseIndex n j) :
    ((univ : Finset (Plaquette 4 (scaleIndex n (j+1)))).filter (fun p=>i∈fineSupport n j p)).card≤64 := by
  let E : Finset (Link 4 (scaleIndex n (j+1))):=univ.filter (fun e=>i∈finestSupport n j e)
  have hE : E.card≤1:=finest_incidence_le n j i
  have hs : univ.filter (fun p : Plaquette 4 (scaleIndex n (j+1))=>i∈fineSupport n j p)⊆
      E.biUnion (fun e=>univ.filter (fun p : Plaquette 4 (scaleIndex n (j+1))=>e∈support p)):=by
    intro p hp
    obtain ⟨e,he,hi⟩:=mem_biUnion.mp (mem_filter.mp hp).2
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,hi⟩,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  apply (card_le_card hs).trans
  exact (card_biUnion_le_card_mul _ _ 64 (fun e _=>card_incident_le 4 _ e)).trans
    (by nlinarith only [hE])

lemma factor_incidence_le (n j : ℕ) (i : NoiseIndex n j) :
    ((univ : Finset (FactorIndex n j)).filter (fun f=>i∈factorSupport n j f)).card≤67 := by
  let A:=(univ : Finset (Plaquette 4 (scaleIndex n (j+1)))).filter (fun p=>i∈fineSupport n j p)
  let B:=(univ : Finset (KernelIndex n j)).filter (fun k=>i∈kernelSupport n j k)
  have hk : B.card≤3:=by
    have h:=kernel_finest_incidence_le n j i
    dsimp only [B]
    omega
  have hf : A.card≤64:=fine_incidence_le n j i
  have hs : univ.filter (fun f : FactorIndex n j=>i∈factorSupport n j f)⊆A.disjSum B:=by
    intro f hh
    cases f with
    | inl p=>exact Finset.inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hh).2⟩)
    | inr k=>exact Finset.inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hh).2⟩)
  have h:= (card_le_card hs).trans_eq (Finset.card_disjSum A B)
  omega

def touching (n j : ℕ) (S : Finset (NoiseIndex n j)) : Finset (FactorIndex n j):=
  univ.filter (fun f=>(factorSupport n j f ∩ S).Nonempty)

def collar (n j : ℕ) (S : Finset (NoiseIndex n j)) : Finset (NoiseIndex n j):=
  S ∪ (touching n j S).biUnion (factorSupport n j)

lemma subset_collar (n j : ℕ) (S : Finset (NoiseIndex n j)) : S⊆collar n j S:=subset_union_left

lemma factor_subset_collar (n j : ℕ) (S : Finset (NoiseIndex n j)) (f : FactorIndex n j)
    (hf : f∈touching n j S) : factorSupport n j f⊆collar n j S := by
  intro i hi
  exact mem_union_right _ (mem_biUnion.mpr ⟨f,hf,hi⟩)

lemma card_touching_le (n j : ℕ) (S : Finset (NoiseIndex n j)) : (touching n j S).card≤67*S.card := by
  have hs : touching n j S⊆S.biUnion (fun i=>univ.filter (fun f : FactorIndex n j=>i∈factorSupport n j f)):=by
    intro f hf
    obtain ⟨i,hi⟩:=(mem_filter.mp hf).2
    exact mem_biUnion.mpr ⟨i,(mem_inter.mp hi).2,mem_filter.mpr ⟨mem_univ _,(mem_inter.mp hi).1⟩⟩
  apply (card_le_card hs).trans
  simpa only [Nat.mul_comm] using card_biUnion_le_card_mul S _ 67 (fun i _=>factor_incidence_le n j i)

lemma card_collar_le (n j : ℕ) (S : Finset (NoiseIndex n j)) : (collar n j S).card≤2212*S.card := by
  have ht:=card_touching_le n j S
  have hu:=card_biUnion_le_card_mul (touching n j S) (factorSupport n j) 33
    (fun f _=>card_factorSupport_le n j f)
  have hc:=Finset.card_union_le S ((touching n j S).biUnion (factorSupport n j))
  change (S ∪ (touching n j S).biUnion (factorSupport n j)).card≤_
  nlinarith only [ht,hu,hc]


lemma collar_matches_factor (n j : ℕ) (S : Finset (NoiseIndex n j)) (ξ ζ : NoiseConfig n j)
    (hξζ : ∀i∈collar n j S,i∉S→ξ i=ζ i) (f : FactorIndex n j)
    (hf : ∃i∈S,i∈factorSupport n j f) : ∀i∈factorSupport n j f,i∉S→ξ i=ζ i := by
  obtain ⟨k,hk,hkf⟩:=hf
  have ht : f∈touching n j S:=mem_filter.mpr ⟨mem_univ _,⟨k,mem_inter.mpr ⟨hkf,hk⟩⟩⟩
  exact fun i hi his=>hξζ i (factor_subset_collar n j S f ht hi) his

/-- The actual cost increment is unchanged by remote exterior values. -/
theorem fixedCost_update_difference (n j : ℕ) (β α : ℝ) (V : Field n) (S : Finset (NoiseIndex n j))
    (ξ ζ : NoiseConfig n j) (hξζ : ∀i∈collar n j S,i∉S→ξ i=ζ i) (u v : S → SU2) :
    fixedCost n j β α V (Function.updateFinset ξ S u)-fixedCost n j β α V (Function.updateFinset ζ S u)=
      fixedCost n j β α V (Function.updateFinset ξ S v)-fixedCost n j β α V (Function.updateFinset ζ S v) := by
  have h:=WilsonPinnedIntegral.sum_increment_updateFinset_of_collar (factorValue n j β α V)
    (factorSupport n j) (factorValue_depends n j β α V) S ξ ζ (collar_matches_factor n j S ξ ζ hξζ) u v
  simp_rw [←fixedCost_eq_sum_factorValue] at h
  linarith only [h]

def regionWeight (n j : ℕ) (β α : ℝ) (V : Field n) (S : Finset (NoiseIndex n j))
    (ξ : NoiseConfig n j) : C(S → SU2,ℝ):=
  (fixedWeight n j β α V).comp ⟨Function.updateFinset ξ S,continuous_updateFinset ξ S⟩

lemma regionWeight_pos (n j : ℕ) (β α : ℝ) (V : Field n) (S : Finset (NoiseIndex n j))
    (ξ : NoiseConfig n j) (u : S → SU2) : 0<regionWeight n j β α V S ξ u:=fixedWeight_pos _ _ _ _ _ _

/-- The actual regional kernel with a specified reference measure. Full Haar
and chart-conditioned Haar are instances of this same generated weight. -/
def regionLaw (n j : ℕ) (β α : ℝ) (ν : Measure SU2) (V : Field n) (S : Finset (NoiseIndex n j))
    (ξ : NoiseConfig n j) : Measure (S → SU2):=
  normalizedLaw (Measure.pi (fun _ : S=>ν)) (regionWeight n j β α V S ξ)

lemma regionLaw_probability (n j : ℕ) (β α : ℝ) (ν : Measure SU2) [IsProbabilityMeasure ν]
    (V : Field n) (S : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) :
    IsProbabilityMeasure (regionLaw n j β α ν V S ξ):=
  isProbabilityMeasure_normalizedLaw _ _ (regionWeight_pos n j β α V S ξ)

open Mettapedia.ProbabilityTheory.ConditionalMoments
/-- Exact finite-range conditional transport for the normalized implementing
kernel, with arbitrary remote exterior group fields. -/
theorem regionLaw_collar (n j : ℕ) (β α : ℝ) (ν : Measure SU2) (V : Field n)
    (S : Finset (NoiseIndex n j)) (ξ ζ : NoiseConfig n j)
    (hξζ : ∀i∈collar n j S,i∉S→ξ i=ζ i) :
    regionLaw n j β α ν V S ξ=regionLaw n j β α ν V S ζ := by
  let c:=fixedCost n j β α V (Function.updateFinset ξ S 1)-
    fixedCost n j β α V (Function.updateFinset ζ S 1)
  have he : (fun u=>Real.log (regionWeight n j β α V S ξ u))=
      (fun u=>Real.log (regionWeight n j β α V S ζ u)+(-c)):=by
    funext u
    have h:=fixedCost_update_difference n j β α V S ξ ζ hξζ u 1
    simp only [regionWeight,fixedWeight,ContinuousMap.comp_apply,ContinuousMap.coe_mk,Real.log_exp]
    dsimp only [c]
    linarith only [h]
  rw [regionLaw,regionLaw,normalizedLaw_eq_tilted_log _ _ (regionWeight_pos n j β α V S ξ),
    normalizedLaw_eq_tilted_log _ _ (regionWeight_pos n j β α V S ζ),he,tilted_add_const]

/-- The regional law is precisely the existing exact weighted integration
kernel with the complementary coordinates held fixed. -/
theorem weightedProject_eq_regionLaw (n j : ℕ) (β α : ℝ) (ν : Measure SU2) [IsProbabilityMeasure ν]
    (V : Field n) (S : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) (F : C(NoiseConfig n j,ℝ)) :
    WilsonPinnedIntegral.weightedProject ν (fixedWeight n j β α V) (fixedWeight_pos n j β α V) Sᶜ F ξ=
      ∫u,F (Function.updateFinset ξ S u) ∂regionLaw n j β α ν V S ξ := by
  rw [regionLaw,normalizedLaw_eq_tilted_log _ _ (regionWeight_pos n j β α V S ξ)]
  exact WilsonPinnedIntegral.weightedProject_eq_integral_updateFinset _ _ _ _ _ _

lemma regionLaw_smallHaar_eq (n j : ℕ) (β α r : ℝ) (V : Field n)
    (S : Finset (NoiseIndex n j)) (b : HistoryTangent n j) :
    regionLaw n j β α (smallHaar r) V S (fun i=>expChart (b i))=
      frozenGroupSmallFieldLaw n j β α r V S b:=rfl

lemma plaquette_update_eq (n j : ℕ) (V : Field n) (S : Finset (NoiseIndex n j))
    (ξ ζ : NoiseConfig n j) (hξζ : ∀i∈collar n j S,i∉S→ξ i=ζ i)
    (p : Plaquette 4 (scaleIndex n (j+1))) (hp : (fineSupport n j p∩S).Nonempty) (u : S → SU2) :
    groupFinePlaquetteMark n j V p (Function.updateFinset ξ S u)=
      groupFinePlaquetteMark n j V p (Function.updateFinset ζ S u) := by
  apply finePlaquette_depends
  intro i hi
  by_cases his : i∈S
  · simp only [Function.updateFinset,his,↓reduceDIte]
  · simp only [Function.updateFinset,his,↓reduceDIte]
    exact hξζ i (factor_subset_collar n j S (.inl p) (mem_filter.mpr ⟨mem_univ _,hp⟩) hi) his

/-- Only the collar must be small. Fields beyond it may be arbitrary,
including points outside every logarithmic chart and zero path means. -/
theorem regional_finePlaquette_variance_le {α : ℝ} (hα : 0<α) (j : ℕ) {β : ℝ}
    (hβ : fixedSmallFieldBeta α j≤β) {r : ℝ} (hr : 0<r) (hrr : r≤localRadius α j)
    (n : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (S : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) (b : HistoryTangent n j)
    (hb : ∀i∈collar n j S,i∉S→‖b i‖≤2*r)
    (hξ : ∀i∈collar n j S,i∉S→ξ i=expChart (b i))
    (p : Plaquette 4 (scaleIndex n (j+1))) (hp : (fineSupport n j p∩S).Nonempty) :
    _root_.ProbabilityTheory.variance
      (fun u=>groupFinePlaquetteMark n j V p (Function.updateFinset ξ S u))
      (regionLaw n j β α (smallHaar r) V S ξ)≤288/(β*fixedClassicalHessianRate α j) := by
  let b₀ : HistoryTangent n j:=fun i=>if i∈collar n j S then b i else 0
  have hb₀ : ∀i∉S,‖b₀ i‖≤2*r:=by
    intro i his
    dsimp only [b₀]
    split_ifs with hi
    · exact hb i hi his
    · simpa only [norm_zero] using (mul_nonneg (by norm_num : (0:ℝ)≤2) hr.le)
  have hx : ∀i∈collar n j S,i∉S→ξ i=expChart (b₀ i):=by
    intro i hi his
    simpa only [b₀,hi,ite_true] using hξ i hi his
  have hm : (fun u : S → SU2=>groupFinePlaquetteMark n j V p (Function.updateFinset ξ S u))=
      (fun u=>groupFinePlaquetteMark n j V p (Function.updateFinset (fun i=>expChart (b₀ i)) S u)):=
    funext (plaquette_update_eq n j V S ξ (fun i=>expChart (b₀ i)) hx p hp)
  rw [regionLaw_collar n j β α (smallHaar r) V S ξ (fun i=>expChart (b₀ i)) hx,regionLaw_smallHaar_eq,hm]
  exact frozenGroupSmallFieldLaw_finePlaquette_variance_le hα j hβ hr hrr n V hV S b₀ hb₀ p



open SU2WilsonAveragedEntropy SU2WilsonAveragedPressure SU2WilsonBlockIntegration

lemma referenceFamily_flat (n : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (referenceFamily n V k)=0 := by
  intro k
  induction k with
  | zero=>exact hV
  | succ k ih=>
    change SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex (scaleIndex n k)) (referenceLift (referenceFamily n V k))=0
    rw [SU2WilsonAssembly.ScaleTwo.totalAction_referenceLift,ih,mul_zero]

lemma potential_pair_symm (u v : SU2) : potential (u*v⁻¹)=potential (v*u⁻¹) := by
  have h:=SU2WilsonAssembly.ScaleTwo.TreeGauge.ReflectionSource.potential_inv (v*u⁻¹)
  simpa only [mul_inv_rev,inv_inv] using h

lemma softPenalty_relative_parent_bound {n : ℕ} (P R : Field n) (U : Field (doubleIndex n)) :
    softPenalty P U≤(1/2:ℝ)*rootedDistance R U+
      4*(∑l : Link 4 n,potential (P l*(R l)⁻¹)) := by
  have ht:=rootedDistance_triangle_reference R P U
  have hs:=softPenalty_le_rootedDistance P U
  have he : (∑l : Link 4 n,potential (R l*(P l)⁻¹))=∑l : Link 4 n,potential (P l*(R l)⁻¹):=
    sum_congr rfl (fun l _=>potential_pair_symm _ _)
  rw [he] at ht
  linarith only [ht,hs]

lemma historyPenalty_flat_noise_upper (n : ℕ) : ∀j (V : Field n) (u : NoiseConfig n j),
    historyPenalty n j (V,fixedRootMap n j V u)+
      4*(∑e : Link 4 (scaleIndex n (j+1)),potential
        (finestField n j (fixedRootMap n j V u) e*(referenceFamily n V (j+1) e)⁻¹))≤
      (9/2:ℝ)*noisePotential n j u := by
  intro j
  induction j with
  | zero=>
    intro V u
    have h:=softPenalty_le_rootedDistance V (rootedSection n V u)
    rw [rootedDistance_rootedSection] at h
    change softPenalty V (rootedSection n V u)+
      4*(∑e : Link 4 (doubleIndex n),potential (rootedSection n V u e*(referenceLift V e)⁻¹))≤_
    rw [fullDistance_rootedSection]
    change softPenalty V (rootedSection n V u)+(4:ℝ)*(∑i : RootIndex n,potential (u i))≤
      (9/2:ℝ)*∑i : RootIndex n,potential (u i)
    have hn : 0≤∑i : RootIndex n,potential (u i):=sum_nonneg (fun _ _=>(potential_bounds _).1)
    linarith only [h,hn]
  | succ j ih=>
    intro V u
    let h:=fixedRootMap n j V (fun i=>u (.inl i))
    let P:=finestField n j h
    let R:=referenceFamily n V (j+1)
    let U:=rootedSection (scaleIndex n (j+1)) R (fun i=>u (.inr i))
    have hi:=ih V (fun i=>u (.inl i))
    have hs:=softPenalty_relative_parent_bound P R U
    have hd : rootedDistance R U=∑i : RootIndex (scaleIndex n (j+1)),potential (u (.inr i)):=
      rootedDistance_rootedSection _ _ _
    have hf : (∑e : Link 4 (scaleIndex n (j+2)),potential
        (U e*(referenceFamily n V (j+2) e)⁻¹))=
        ∑i : RootIndex (scaleIndex n (j+1)),potential (u (.inr i)):=fullDistance_rootedSection _ _ _
    change softPenalty P U+historyPenalty n j (V,h)+
      4*(∑e : Link 4 (scaleIndex n (j+2)),potential (U e*(referenceFamily n V (j+2) e)⁻¹))≤_
    rw [hd] at hs
    rw [hf,noisePotential_succ]
    dsimp only [P,R,h] at hs ⊢
    linarith only [hi,hs]

/-- Every flat background has the same upper coefficient, before volume
and depth. The actual history is unchanged. -/
theorem historyAction_flat_noise_upper {α : ℝ} (hα : 0≤α) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (u : NoiseConfig n j) :
    historyAction n j α (V,fixedRootMap n j V u)≤vacuumCoefficient α*noisePotential n j u := by
  let U:=finestField n j (fixedRootMap n j V u)
  let R:=referenceFamily n V j
  have hU : WilsonBlockGauge.gaugeFix U=U:=by
    cases j with
    | zero=>exact SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField _ _ _
    | succ j=>exact SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField _ _ _
  have hfine:=action_le_rootedDistance R U
  rw [referenceFamily_flat n V hV j,mul_zero,add_zero] at hfine
  rw [rootedDistance,hU] at hfine
  have hm:=fixed_finest_distance_le_noise n j V u
  have hp:=historyPenalty_flat_noise_upper n j V u
  have hmass : 0≤∑e : Link 4 (scaleIndex n (j+1)),potential
      (U e*(referenceFamily n V (j+1) e)⁻¹):=sum_nonneg (fun _ _=>(potential_bounds _).1)
  have hs : SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) U≤512*noisePotential n j u:=by
    change SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex (scaleIndex n j)) U≤_ at hfine
    change (∑e : Link 4 (scaleIndex n (j+1)),potential (U e*(referenceFamily n V (j+1) e)⁻¹))≤_ at hm
    exact hfine.trans (mul_le_mul_of_nonneg_left hm (by norm_num))
  have hpen : historyPenalty n j (V,fixedRootMap n j V u)≤(9/2:ℝ)*noisePotential n j u:=by
    linarith only [hp,hmass]
  have hmul:=mul_le_mul_of_nonneg_left hpen hα
  change SU2WilsonAssembly.ScaleTwo.totalAction _ U+α*historyPenalty n j (V,fixedRootMap n j V u)≤_
  unfold vacuumCoefficient
  nlinarith only [hs,hmul]

lemma fixedCost_potential_lower {α β : ℝ} (hα : 0<α) (hβ : 0<β) (n j : ℕ) (V : Field n) (u : NoiseConfig n j) :
    β*fixedNoiseRate α j*noisePotential n j u≤fixedCost n j β α V u := by
  have h:=fixedWeight_potential_bound hα hβ n j V u
  have hh : Real.exp (-fixedCost n j β α V u)≤Real.exp (-β*fixedNoiseRate α j*noisePotential n j u):=by
    simpa only [fixedWeight,ContinuousMap.coe_mk,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      noisePotential,SU2HaarLaplace.coordinatePotential] using h
  have hc:=Real.exp_le_exp.mp hh
  linarith only [hc]

lemma fixedCost_flat_potential_upper {α β : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (u : NoiseConfig n j) :
    fixedCost n j β α V u≤2*β*vacuumCoefficient α*noisePotential n j u := by
  obtain ⟨hb,hcost⟩:=historyCost_multiplicative hα (by norm_num : (0:ℝ)<1) j hβ
  have h:= (hcost n V (fixedRootMap n j V u)).2
  have hu:=mul_le_mul_of_nonneg_left (historyAction_flat_noise_upper hα.le n j V hV u)
    (show 0≤2*β by positivity)
  change historyCost n j β α (V,fixedRootMap n j V u)≤_
  nlinarith only [h,hu]


lemma noisePotential_update_split (n j : ℕ) (S : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) (u : S → SU2) :
    noisePotential n j (Function.updateFinset ξ S u)=SU2HaarLaplace.coordinatePotential u+
      ∑i : {i : NoiseIndex n j // i∉S},potential (ξ i) := by
  let f:=fun i : NoiseIndex n j=>potential (Function.updateFinset ξ S u i)
  have h : (∑i : S,f i)+(∑i : {i : NoiseIndex n j // i∉S},f i)=∑i : NoiseIndex n j,f i:=by
    rw [Finset.sum_coe_sort S f,←Finset.sum_subtype (p:=fun i : NoiseIndex n j=>i∉S) Sᶜ (fun i=>Finset.mem_compl) f]
    exact Finset.sum_add_sum_compl S f
  rw [noisePotential,←h]
  dsimp only [f,SU2HaarLaplace.coordinatePotential]
  apply congrArg₂ (fun a b : ℝ=>a+b)
  · apply sum_congr rfl
    intro i _
    simp only [Function.updateFinset,i.property,↓reduceDIte]
  · apply sum_congr rfl
    intro i _
    simp only [Function.updateFinset,i.property,↓reduceDIte]

lemma noisePotential_update_bounds (n j : ℕ) (S : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) (u : S → SU2) :
    SU2HaarLaplace.coordinatePotential u≤noisePotential n j (Function.updateFinset ξ S u) ∧
      noisePotential n j (Function.updateFinset ξ S u)≤SU2HaarLaplace.coordinatePotential u+noisePotential n j ξ := by
  have hn : 0≤∑i : {i : NoiseIndex n j // i∉S},potential (ξ i):=sum_nonneg (fun _ _=>(potential_bounds _).1)
  have hp : 0≤∑i : {i : NoiseIndex n j // i∈S},potential (ξ i):=sum_nonneg (fun _ _=>(potential_bounds _).1)
  have h : (∑i : S,potential (ξ i))+
      (∑i : {i : NoiseIndex n j // i∉S},potential (ξ i))=noisePotential n j ξ:=by
    rw [Finset.sum_coe_sort S (fun i=>potential (ξ i)),
      ←Finset.sum_subtype (p:=fun i : NoiseIndex n j=>i∉S) Sᶜ (fun i=>Finset.mem_compl) (fun i=>potential (ξ i))]
    exact Finset.sum_add_sum_compl S (fun i=>potential (ξ i))
  rw [noisePotential_update_split]
  constructor
  · exact le_add_of_nonneg_right hn
  · exact add_le_add le_rfl ((le_add_of_nonneg_left hp).trans h.le)

lemma integral_exp_coordinatePotential {ι : Type*} [Fintype ι] (t : ℝ) :
    (∫u : ι → SU2,Real.exp (-t*SU2HaarLaplace.coordinatePotential u))=oneLinkPartition t^Fintype.card ι := by
  have he (u : ι → SU2) : Real.exp (-t*SU2HaarLaplace.coordinatePotential u)=
      ∏i : ι,Real.exp (-t*potential (u i)):=by
    rw [SU2HaarLaplace.coordinatePotential,mul_sum,Real.exp_sum]
  simp_rw [he]
  simpa only [oneLinkPartition,Thermal.laplace,prod_const,card_univ] using
    integral_fintype_prod_volume_eq_prod (fun _ : ι=>fun v : SU2=>Real.exp (-t*potential v))

lemma regional_partition_lower {α β : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (S : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) :
    Real.exp (-(2*β*vacuumCoefficient α)*noisePotential n j ξ)*
      oneLinkPartition (2*β*vacuumCoefficient α)^S.card≤∫u : S → SU2,regionWeight n j β α V S ξ u := by
  have hb : 0<β:=(historyCost_multiplicative hα (by norm_num : (0:ℝ)<1) j hβ).1
  have hC : 0≤2*β*vacuumCoefficient α:=by unfold vacuumCoefficient;positivity
  calc
    _ =∫u : S → SU2,Real.exp (-(2*β*vacuumCoefficient α)*noisePotential n j ξ)*
        Real.exp (-(2*β*vacuumCoefficient α)*SU2HaarLaplace.coordinatePotential u):=by
      rw [integral_const_mul,integral_exp_coordinatePotential,Fintype.card_coe]
    _ ≤∫u : S → SU2,regionWeight n j β α V S ξ u := by
      apply integral_mono
        (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume (by unfold SU2HaarLaplace.coordinatePotential;fun_prop))
        (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume (regionWeight n j β α V S ξ).continuous)
      intro u
      change _≤Real.exp (-fixedCost n j β α V (Function.updateFinset ξ S u))
      dsimp only
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h:=fixedCost_flat_potential_upper hα j hβ n V hV (Function.updateFinset ξ S u)
      have hu:=mul_le_mul_of_nonneg_left (noisePotential_update_bounds n j S ξ u).2 hC
      linarith only [h,hu]

lemma regionLaw_real_apply (n j : ℕ) (β α : ℝ) (ν : Measure SU2) [IsProbabilityMeasure ν]
    (V : Field n) (S : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j)
    (A : Set (S → SU2)) (hA : MeasurableSet A) :
    (regionLaw n j β α ν V S ξ).real A=
      (∫u in A,regionWeight n j β α V S ξ u ∂Measure.pi (fun _ : S=>ν))/
        (∫u,regionWeight n j β α V S ξ u ∂Measure.pi (fun _ : S=>ν)) := by
  let W:=regionWeight n j β α V S ξ
  have hW : ∀u,0<W u:=regionWeight_pos n j β α V S ξ
  have hz:=partition_pos (Measure.pi (fun _ : S=>ν)) W hW
  rw [regionLaw,normalizedLaw_eq_tilted_log _ _ hW,measureReal_def,tilted_apply_eq_ofReal_integral' _ hA]
  simp only [Real.exp_log (hW _)]
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun u=>div_nonneg (hW u).le hz.le)),integral_div]

lemma regional_bad_numerator {α β : ℝ} (hα : 0<α) (hβ : 0<β) (n j : ℕ) (V : Field n)
    (S : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) (δ : ℝ) :
    (∫u : S → SU2 in {u | δ*(S.card:ℝ)≤SU2HaarLaplace.coordinatePotential u},regionWeight n j β α V S ξ u)≤
      Real.exp (-β*fixedNoiseRate α j*δ*(S.card:ℝ)) := by
  let A : Set (S → SU2):={u | δ*(S.card:ℝ)≤SU2HaarLaplace.coordinatePotential u}
  have hA : MeasurableSet A:=by
    apply measurableSet_le measurable_const
    unfold SU2HaarLaplace.coordinatePotential
    fun_prop
  have hweight (u : S → SU2) (hu : u∈A) : regionWeight n j β α V S ξ u≤
      Real.exp (-β*fixedNoiseRate α j*δ*(S.card:ℝ)):=by
    change Real.exp (-fixedCost n j β α V (Function.updateFinset ξ S u))≤_
    apply Real.exp_le_exp.mpr
    have hc:=fixedCost_potential_lower hα hβ n j V (Function.updateFinset ξ S u)
    have hu':=mul_le_mul_of_nonneg_left ((le_trans hu (noisePotential_update_bounds n j S ξ u).1))
      (mul_nonneg hβ.le (fixedNoiseRate_pos hα j).le)
    nlinarith only [hc,hu']
  have hi:=CompactTransferGap.IntegralKernel.integrable_continuous_fun volume (regionWeight n j β α V S ξ).continuous
  have hm:=setIntegral_mono_on hi.integrableOn (integrable_const (Real.exp (-β*fixedNoiseRate α j*δ*(S.card:ℝ)))).integrableOn hA hweight
  have hp : (volume : Measure (S → SU2)).real A≤1:=by
    simpa only [probReal_univ] using measureReal_mono (μ:=(volume : Measure (S → SU2))) (Set.subset_univ A)
  apply hm.trans
  simpa only [setIntegral_const,smul_eq_mul] using mul_le_of_le_one_left
    (Real.exp_pos (-β*fixedNoiseRate α j*δ*(S.card:ℝ))).le hp



/-- Preserve exactly the collar exterior. This comparison configuration is
used only inside the exact conditional-law identity. -/
def collarExterior (n j : ℕ) (S : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) : NoiseConfig n j:=
  fun i=>if i∈collar n j S ∧ i∉S then ξ i else 1

lemma collarExterior_agrees (n j : ℕ) (S : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) :
    ∀i∈collar n j S,i∉S→ξ i=collarExterior n j S ξ i := by
  intro i hi his
  simp [collarExterior,hi,his]

lemma collarExterior_potential_le (n j : ℕ) (S : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j)
    {ε : ℝ} (hε : 0≤ε) (hξ : ∀i∈collar n j S,i∉S→potential (ξ i)≤ε) :
    noisePotential n j (collarExterior n j S ξ)≤ε*((collar n j S).card:ℝ) := by
  have hp (i : NoiseIndex n j) : potential (collarExterior n j S ξ i) ≤ if i∈collar n j S then ε else 0:=by
    by_cases hi : i∈collar n j S
    · by_cases his : i∈S
      · simpa [collarExterior,hi,his,SU2WilsonAssembly.Periodic.potential_one] using hε
      · simpa [collarExterior,hi,his] using hξ i hi his
    · simp [collarExterior,hi,SU2WilsonAssembly.Periodic.potential_one]
  have h:=sum_le_sum (fun i (_ : i∈(univ : Finset (NoiseIndex n j)))=>hp i)
  simpa only [noisePotential,Finset.sum_ite,Finset.sum_const_zero,add_zero,
    Finset.filter_univ_mem,Finset.sum_const,nsmul_eq_mul,mul_comm] using h

/-- All thresholds precede volume, flat retained fields and selected regions. -/
def activityThreshold (α : ℝ) (j : ℕ) (δ : ℝ) : ℝ:=
  max (normalizerThreshold α 1 j)
    (correctionThreshold (2*vacuumCoefficient α) (fixedNoiseRate α j*δ/4))

def quietThreshold (α : ℝ) (j : ℕ) (δ : ℝ) : ℝ:=
  fixedNoiseRate α j*δ/(17696*vacuumCoefficient α)

lemma quietThreshold_pos {α δ : ℝ} (hα : 0<α) (j : ℕ) (hδ : 0<δ) : 0<quietThreshold α j δ:=by
  unfold quietThreshold vacuumCoefficient
  exact div_pos (mul_pos (fixedNoiseRate_pos hα j) hδ) (by positivity)

lemma activityThreshold_pos {α : ℝ} (hα : 0<α) (j : ℕ) (δ : ℝ) : 0<activityThreshold α j δ := by
  have h:=(historyCost_multiplicative hα (by norm_num : (0:ℝ)<1) j (le_refl (normalizerThreshold α 1 j))).1
  exact h.trans_le (le_max_left _ _)

lemma activity_partition_lower {α δ β : ℝ} (hα : 0<α) (j : ℕ) (hδ : 0<δ)
    (hβ : activityThreshold α j δ≤β) (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (S : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j)
    (hξ : 8*vacuumCoefficient α*noisePotential n j ξ≤fixedNoiseRate α j*δ*(S.card:ℝ)) :
    Real.exp (-β*fixedNoiseRate α j*δ*(S.card:ℝ)/2)≤∫u : S → SU2,regionWeight n j β α V S ξ u := by
  have hC : 0<vacuumCoefficient α:=by unfold vacuumCoefficient;positivity
  have hc:=fixedNoiseRate_pos hα j
  have hδ' : 0<fixedNoiseRate α j*δ/4:=by positivity
  obtain ⟨hb,hp⟩:=kernelCorrection_le_of_threshold (show 0≤2*vacuumCoefficient α by positivity) hδ'
    ((le_max_right _ _).trans hβ)
  rw [kernelCorrection_eq_neg_log_laplace,show 2*vacuumCoefficient α*β=2*β*vacuumCoefficient α by ring] at hp
  have hP : Real.exp (-β*fixedNoiseRate α j*δ/4)≤oneLinkPartition (2*β*vacuumCoefficient α):=by
    rw [←Real.exp_log (oneLinkPartition_pos (2*β*vacuumCoefficient α))]
    apply Real.exp_le_exp.mpr
    linarith only [hp]
  have hpow:=pow_le_pow_left₀ (Real.exp_pos (-β*fixedNoiseRate α j*δ/4)).le hP S.card
  have hex : Real.exp (-β*fixedNoiseRate α j*δ/4)^S.card=
      Real.exp (-β*fixedNoiseRate α j*δ*(S.card:ℝ)/4):=by
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  rw [hex] at hpow
  have hbnd : Real.exp (-β*fixedNoiseRate α j*δ*(S.card:ℝ)/4)≤
      Real.exp (-(2*β*vacuumCoefficient α)*noisePotential n j ξ):=by
    apply Real.exp_le_exp.mpr
    have h:=mul_le_mul_of_nonneg_left hξ (div_nonneg hb.le (by norm_num : (0:ℝ)≤4))
    nlinarith only [h]
  have hm:=mul_le_mul hbnd hpow (Real.exp_pos _).le (Real.exp_pos _).le
  have he : Real.exp (-β*fixedNoiseRate α j*δ*(S.card:ℝ)/4)*
      Real.exp (-β*fixedNoiseRate α j*δ*(S.card:ℝ)/4)=Real.exp (-β*fixedNoiseRate α j*δ*(S.card:ℝ)/2):=by
    rw [←Real.exp_add]
    congr 1
    ring
  rw [he] at hm
  exact hm.trans (regional_partition_lower hα j ((le_max_left _ _).trans hβ) n V hV S ξ)

/-- Exponential suppression under the full selected Haar law, subject to an
explicit local collar budget. No whole-volume chart restriction is used. -/
theorem regional_noise_tail_of_budget {α δ β : ℝ} (hα : 0<α) (j : ℕ) (hδ : 0<δ)
    (hβ : activityThreshold α j δ≤β) (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (S : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j)
    (hξ : 8*vacuumCoefficient α*noisePotential n j (collarExterior n j S ξ)≤fixedNoiseRate α j*δ*(S.card:ℝ)) :
    (regionLaw n j β α volume V S ξ).real {u | δ*(S.card:ℝ)≤SU2HaarLaplace.coordinatePotential u}≤
      Real.exp (-β*fixedNoiseRate α j*δ*(S.card:ℝ)/2) := by
  have hb : 0<β:=(activityThreshold_pos hα j δ).trans_le hβ
  let ζ:=collarExterior n j S ξ
  have he:=regionLaw_collar n j β α volume V S ξ ζ (collarExterior_agrees n j S ξ)
  rw [he]
  let A : Set (S → SU2):={u | δ*(S.card:ℝ)≤SU2HaarLaplace.coordinatePotential u}
  have hA : MeasurableSet A:=by apply measurableSet_le measurable_const;unfold SU2HaarLaplace.coordinatePotential;fun_prop
  rw [regionLaw_real_apply n j β α volume V S ζ A hA,←MeasureTheory.volume_pi]
  have hz:=partition_pos volume (regionWeight n j β α V S ζ) (regionWeight_pos n j β α V S ζ)
  have hn:=regional_bad_numerator hα hb n j V S ζ δ
  have hd:=activity_partition_lower hα j hδ hβ n V hV S ζ hξ
  calc
    _ ≤ Real.exp (-β*fixedNoiseRate α j*δ*(S.card:ℝ))/(∫u : S → SU2,regionWeight n j β α V S ζ u):=
      div_le_div_of_nonneg_right hn hz.le
    _ ≤ Real.exp (-β*fixedNoiseRate α j*δ*(S.card:ℝ))/Real.exp (-β*fixedNoiseRate α j*δ*(S.card:ℝ)/2):=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hd
    _ = _:=by rw [←Real.exp_sub];congr 1;ring

/-- A volume-independent local bad-region bound. The collar threshold is
strictly stronger than the bad-interior threshold; both remain explicit. -/
theorem regional_noise_tail_le {α δ β : ℝ} (hα : 0<α) (j : ℕ) (hδ : 0<δ)
    (hβ : activityThreshold α j δ≤β) (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (S : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j)
    (hξ : ∀i∈collar n j S,i∉S→potential (ξ i)≤quietThreshold α j δ) :
    (regionLaw n j β α volume V S ξ).real {u | δ*(S.card:ℝ)≤SU2HaarLaplace.coordinatePotential u}≤
      Real.exp (-β*fixedNoiseRate α j*δ*(S.card:ℝ)/2) := by
  apply regional_noise_tail_of_budget hα j hδ hβ n V hV S ξ
  have hC : 0<vacuumCoefficient α:=by unfold vacuumCoefficient;positivity
  have hq:=(quietThreshold_pos hα j hδ).le
  have h1:=collarExterior_potential_le n j S ξ hq hξ
  have h2 : ((collar n j S).card:ℝ)≤2212*(S.card:ℝ):=by exact_mod_cast card_collar_le n j S
  have h:=mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hq))
    (show 0≤8*vacuumCoefficient α by positivity)
  have he : 8*vacuumCoefficient α*(quietThreshold α j δ*(2212*(S.card:ℝ)))=
      fixedNoiseRate α j*δ*(S.card:ℝ):=by
    unfold quietThreshold
    field_simp [hC.ne']; ring
  exact h.trans_eq he


lemma fixedNoiseRate_le_one {α : ℝ} (hα : 0<α) (j : ℕ) : fixedNoiseRate α j≤1 := by
  have hF : 1≤fixedNoiseFactor α j:=by
    have h:=fixedNoiseFactor_lower hα j
    have hd : 0≤32/α:=div_nonneg (by norm_num) hα.le
    linarith only [h,hd]
  have hR : 1≤curvatureAmplification α j+1:=by linarith only [curvatureAmplification_pos hα j]
  have hp : 1≤fixedNoiseFactor α j*(curvatureAmplification α j+1):=by
    have h:=mul_le_mul_of_nonneg_left hR (fixedNoiseFactor_pos hα j).le
    exact hF.trans (by simpa only [mul_one] using h)
  have h:=one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hp
  simpa only [fixedNoiseRate,one_div,inv_one] using h

lemma quietThreshold_lt {α δ : ℝ} (hα : 0<α) (j : ℕ) (hδ : 0<δ) : quietThreshold α j δ<δ := by
  have hC : 512≤vacuumCoefficient α:=by unfold vacuumCoefficient;linarith only [hα]
  have hd : 0<17696*vacuumCoefficient α:=by linarith only [hC]
  unfold quietThreshold
  apply (div_lt_iff₀ hd).mpr
  have h:=mul_le_mul_of_nonneg_right (fixedNoiseRate_le_one hα j) hδ.le
  nlinarith only [h,hC,hδ]

/-- In particular, an entirely bad selected region is exponentially unlikely
under its actual full Haar kernel when the stronger collar condition holds. -/
theorem regional_all_bad_le {α δ β : ℝ} (hα : 0<α) (j : ℕ) (hδ : 0<δ)
    (hβ : activityThreshold α j δ≤β) (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (S : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j)
    (hξ : ∀i∈collar n j S,i∉S→potential (ξ i)≤quietThreshold α j δ) :
    (regionLaw n j β α volume V S ξ).real {u | ∀i : S,δ≤potential (u i)}≤
      Real.exp (-β*fixedNoiseRate α j*δ*(S.card:ℝ)/2) := by
  have :=regionLaw_probability n j β α volume V S ξ
  have hs : {u : S → SU2 | ∀i : S,δ≤potential (u i)}⊆
      {u : S → SU2 | δ*(S.card:ℝ)≤SU2HaarLaplace.coordinatePotential u}:=by
    intro u hu
    change δ*(S.card:ℝ)≤SU2HaarLaplace.coordinatePotential u
    have h:=sum_le_sum (fun i (_ : i∈(univ : Finset S))=>hu i)
    simpa only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_comm,SU2HaarLaplace.coordinatePotential] using h
  exact (measureReal_mono (μ:=regionLaw n j β α volume V S ξ) hs).trans
    (regional_noise_tail_le hα j hδ hβ n V hV S ξ hξ)


end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRegional
