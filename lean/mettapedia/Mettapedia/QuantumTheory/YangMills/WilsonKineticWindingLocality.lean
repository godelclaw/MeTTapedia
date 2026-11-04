import Mettapedia.QuantumTheory.YangMills.WilsonOrderedLie
import Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingResponse
import Mettapedia.QuantumTheory.YangMills.WilsonKineticLocality
import Mettapedia.Combinatorics.PolymerGas.Lattice

/-!
# Supported ordered responses of the Wilson winding correction

The signed Gram correction reconstructs exactly from a double coefficient
sum of gauge-invariant interactions with their actual integer-path supports.
Each support has a linear-cost Steiner network; every nonzero interaction
has a nonzero winding witness. A fixed link belongs to only linearly many
translated supports at fixed displacement.

For eta = factorDecayRate, rho = eta/128, B = coefficientBudget and
0 <= epsilon <= eta/1024, the rooted sum of r-fold ordered response norms,
weighted by exp(2 epsilon (card S + treeLength S)), is bounded by

  96 B^2 (2r+1)! / rho^(2r+1) * exp(7 eta/32) * exp(-eta (n+3)/32).

The constant precedes volume, depth, all SU(2) fields and all unit rotation
frames. All supported words, including repeated links, are summed. Absolute
convergence and derivative witnesses identify their sum with the true
ordered responses of the reconstructed correction.

These are estimates for the constructed kinetic reference. They do not
compare it to the finite-beta generated Haar action or pay its source
partitions, bad-region activities or signed contact-minus-variance reserve.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Finset Filter
open scoped Classical Topology Quaternion ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonKineticWinding
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedBlock SU2WilsonAveragedPaths SU2WilsonBlockIntegration
open WilsonKineticReference WilsonKineticResponse WilsonKineticLocality
open Mettapedia.Combinatorics.PolymerGas Mettapedia.Analysis.ExponentialLattice

lemma integerPoint_translate {n : ℕ} (a x : Site 4 n) (k : Fin 4 → ℤ) (r : ℕ) :
    integerPoint (a+x) k r=a+integerPoint x k r := by
  funext μ
  simp [integerPoint,add_assoc]

def integerConnectorEdges {n : ℕ} (x : Site 4 n) (k : Fin 4 → ℤ) : Finset (Link 4 n) :=
  axisEdges (integerPoint x k 0) 0 (k 0) ∪
  axisEdges (integerPoint x k 1) 1 (k 1) ∪
  axisEdges (integerPoint x k 2) 2 (k 2) ∪
  axisEdges (integerPoint x k 3) 3 (k 3)

lemma card_integerConnectorEdges_le {n : ℕ} (x : Site 4 n) (k : Fin 4 → ℤ) :
    (integerConnectorEdges x k).card≤length k := by
  have h0:=card_axisEdges_le (integerPoint x k 0) 0 (k 0)
  have h1:=card_axisEdges_le (integerPoint x k 1) 1 (k 1)
  have h2:=card_axisEdges_le (integerPoint x k 2) 2 (k 2)
  have h3:=card_axisEdges_le (integerPoint x k 3) 3 (k 3)
  unfold integerConnectorEdges
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add h0 h1)) h2)) h3).trans_eq
  simp only [length,Fin.sum_univ_four]

lemma integerConnector_depends {n : ℕ} {E : Type*} [Group E] (U W : Link 4 n → E)
    (x : Site 4 n) (k : Fin 4 → ℤ)
    (h : ∀e∈integerConnectorEdges x k,U e=W e) :
    integerConnector U x k=integerConnector W x k := by
  have hh (μ : Fin 4) : axisTransport U (integerPoint x k μ.val) μ (k μ)=
      axisTransport W (integerPoint x k μ.val) μ (k μ) := by
    apply axis_depends
    intro e he
    apply h e
    fin_cases μ <;> simp only [integerConnectorEdges,mem_union] <;> tauto
  unfold integerConnector
  exact congrArg₂ (·*·) (congrArg₂ (·*·) (congrArg₂ (·*·) (hh 0) (hh 1)) (hh 2)) (hh 3)

lemma integerConnectorEdges_translate {n : ℕ} (a x : Site 4 n) (k : Fin 4 → ℤ) :
    integerConnectorEdges (a+x) k=(integerConnectorEdges x k).image (translateLink a) := by
  simp only [integerConnectorEdges,integerPoint_translate,axisEdges_translate,image_union]

def integerBasedEdges {n : ℕ} (p : Plaquette 4 n) (k : Fin 4 → ℤ) : Finset (Link 4 n) :=
  integerConnectorEdges p.1 k ∪ support (p.1+residue n k,p.2)

lemma card_integerBasedEdges_le {n : ℕ} (p : Plaquette 4 n) (k : Fin 4 → ℤ) :
    (integerBasedEdges p k).card≤length k+4 :=
  (card_union_le _ _).trans (Nat.add_le_add (card_integerConnectorEdges_le p.1 k) (card_support_le _))

lemma integerBased_depends {n : ℕ} (U W : Field n) (p : Plaquette 4 n) (k : Fin 4 → ℤ)
    (h : ∀e∈integerBasedEdges p k,U e=W e) : integerBased U p k=integerBased W p k := by
  have hc:=integerConnector_depends U W p.1 k (fun e he=>h e (mem_union_left _ he))
  have hp : holonomy (fun i=>U (linkAt (p.1+residue n k,p.2) i))=
      holonomy (fun i=>W (linkAt (p.1+residue n k,p.2) i)) := by
    apply congrArg holonomy
    funext i
    exact h _ (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
  simp only [integerBased,hc,hp]

lemma integerBasedEdges_translate {n : ℕ} (a : Site 4 n) (p : Plaquette 4 n) (k : Fin 4 → ℤ) :
    integerBasedEdges (a+p.1,p.2) k=(integerBasedEdges p k).image (translateLink a) := by
  simp only [integerBasedEdges,integerConnectorEdges_translate,image_union]
  rw [add_assoc,support_translate a (p.1+residue n k,p.2)]

def windingEdges {n : ℕ} (p : Plaquette 4 n) (k : Fin 4 → ℤ) : Finset (Link 4 n) :=
  integerBasedEdges p k ∪ basedEdges p.1 (p.1+residue n k,p.2)

lemma card_windingEdges_le {n : ℕ} (p : Plaquette 4 n) (k : Fin 4 → ℤ) :
    (windingEdges p k).card≤2*length k+8 := by
  have hc:=shortLength_le p.1 k
  have hh:=(card_union_le (integerBasedEdges p k) (basedEdges p.1 (p.1+residue n k,p.2))).trans
    (Nat.add_le_add (card_integerBasedEdges_le p k) (card_basedEdges_le p.1 (p.1+residue n k,p.2)))
  change (windingEdges p k).card≤length k+4+(connectorLength p.1 (p.1+residue n k)+4) at hh
  omega

lemma windingTerm_depends {n : ℕ} (j : ℕ) (U W : Field n) (p : Plaquette 4 n)
    (b : Bool) (k : Fin 4 → ℤ) (h : ∀e∈windingEdges p k,U e=W e) :
    windingTerm j U p b k=windingTerm j W p b k := by
  have hI:=integerBased_depends U W p k (fun e he=>h e (mem_union_left _ he))
  have hS:=basedPlaquette_depends U W p.1 (p.1+residue n k,p.2)
    (fun e he=>h e (mem_union_right _ he))
  simp only [windingTerm,shortBased,hI,hS]

lemma windingEdges_translate {n : ℕ} (a : Site 4 n) (p : Plaquette 4 n) (k : Fin 4 → ℤ) :
    windingEdges (a+p.1,p.2) k=(windingEdges p k).image (translateLink a) := by
  simp only [windingEdges,integerBasedEdges_translate,image_union]
  rw [add_assoc,basedEdges_translate a p.1 (p.1+residue n k,p.2)]

lemma treeNetwork_add_direction {n : ℕ} {S : Finset (Link 4 n)} {r : ℝ}
    (hS : TreeNetwork S r) (x : Site 4 n) (μ ν : Fin 4) (hx : (x,μ)∈S) :
    TreeNetwork (insert (x,ν) S) r := by
  have hz : dist ((x,μ):Link 4 n) (x,ν)=0 := by rw [dist_link_eq_zero_iff]
  have h:=TreeNetwork.join hS (.leaf (x,ν)) (x,μ) (x,ν) hx (mem_singleton_self _)
  simpa only [add_zero,hz,union_singleton] using h

lemma walkEdges_network {n : ℕ} (x : Site 4 n) (ds : List (Fin 4)) :
    ∃T : Finset (Link 4 n), walkEdges x ds⊆T ∧ (x,(0:Fin 4))∈T ∧
      (endpoint x ds,(0:Fin 4))∈T ∧ TreeNetwork T (ds.length:ℝ) := by
  induction ds generalizing x with
  | nil=>exact ⟨{(x,0)},by simp [walkEdges],by simp,by simp [endpoint],by simpa only [List.length_nil,Nat.cast_zero] using TreeNetwork.leaf (x,(0:Fin 4))⟩
  | cons μ ds ih=>
    obtain ⟨T,hT,hroot,hend,htree⟩:=ih (x+step μ)
    have hstep : dist ((x,μ):Link 4 n) (x+step μ,(0:Fin 4))≤1 := by
      have hz : dist ((x,μ):Link 4 n) (x,(0:Fin 4))=0 := by rw [dist_link_eq_zero_iff]
      have hh : dist ((x,(0:Fin 4)):Link 4 n) (x+step μ,(0:Fin 4))≤1 := by
        simpa only [one_smul,Int.natAbs_one,Nat.cast_one,dist_comm] using dist_zstep_le x μ 1
      calc
        dist ((x,μ):Link 4 n) (x+step μ,0) ≤
          dist ((x,μ):Link 4 n) (x,0)+dist ((x,0):Link 4 n) (x+step μ,0) := dist_triangle _ _ _
        _ ≤ 1 := by rw [hz,zero_add];exact hh
    have hj:=TreeNetwork.join (.leaf (x,μ)) htree (x,μ) (x+step μ,0) (by simp) hroot
    have hj' : TreeNetwork (insert (x,μ) T) (ds.length+1:ℝ) := by
      apply TreeNetwork.enlarge (by simpa only [zero_add,singleton_union] using hj)
      linarith only [hstep]
    have he:=treeNetwork_add_direction hj' x μ 0 (by simp)
    refine ⟨insert (x,0) (insert (x,μ) T),?_,by simp,?_,?_⟩
    · intro e he
      simp only [walkEdges,mem_insert] at he
      rcases he with rfl|he
      · simp
      · exact mem_insert_of_mem (mem_insert_of_mem (hT he))
    · exact mem_insert_of_mem (mem_insert_of_mem hend)
    · simpa only [List.length_cons,Nat.cast_add,Nat.cast_one] using he

lemma axisEdges_network {n : ℕ} (x : Site 4 n) (μ : Fin 4) (z : ℤ) :
    ∃T : Finset (Link 4 n),axisEdges x μ z⊆T ∧ (x,(0:Fin 4))∈T ∧
      (x+z • step μ,(0:Fin 4))∈T ∧ TreeNetwork T (z.natAbs:ℝ) := by
  cases z with
  | ofNat k=>
    unfold axisEdges
    split_ifs with h
    · exact False.elim ((not_lt_of_ge (Int.natCast_nonneg k)) h)
    · have hk : (Int.ofNat k).natAbs=k := rfl
      have hs : Int.ofNat k • (step μ : Site 4 n)=k • step μ := by
        exact Nat.cast_smul_eq_nsmul ℤ k (step μ)
      simpa only [hk,hs,List.length_replicate,endpoint_replicate] using
        walkEdges_network x (List.replicate k μ)
  | negSucc k=>
    have hz : Int.negSucc k<0 := by omega
    have hc : Int.negSucc k • (step μ : Site 4 n) = -((k+1) • step μ) := by
      simp [Int.negSucc_eq,neg_smul,add_smul,Nat.cast_smul_eq_nsmul]
    obtain ⟨T,hT,hx,hy,ht⟩:=walkEdges_network (x+Int.negSucc k • step μ) (List.replicate (k+1) μ)
    have he : endpoint (x+Int.negSucc k • step μ) (List.replicate (k+1) μ)=x := by
      rw [endpoint_replicate,hc]
      abel
    refine ⟨T,?_,he ▸ hy,hx,?_⟩
    · simpa only [axisEdges,hz,ite_true,Int.natAbs_negSucc] using hT
    · simpa only [List.length_replicate,Int.natAbs_negSucc] using ht

private lemma join_network_covers {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    {S T : Finset X} {x y z : X} {r s : ℝ}
    (hS : ∃U : Finset X,S⊆U ∧ x∈U ∧ y∈U ∧ TreeNetwork U r)
    (hT : ∃V : Finset X,T⊆V ∧ y∈V ∧ z∈V ∧ TreeNetwork V s) :
    ∃W : Finset X,S∪T⊆W ∧ x∈W ∧ z∈W ∧ TreeNetwork W (r+s) := by
  obtain ⟨U,hU,hx,hy,hnetU⟩:=hS
  obtain ⟨V,hV,hy',hz,hnetV⟩:=hT
  refine ⟨U∪V,union_subset_union hU hV,mem_union_left _ hx,mem_union_right _ hz,?_⟩
  simpa only [dist_self,add_zero] using TreeNetwork.join hnetU hnetV y y hy hy'

lemma integerConnectorEdges_network {n : ℕ} (x : Site 4 n) (k : Fin 4 → ℤ) :
    ∃T : Finset (Link 4 n),integerConnectorEdges x k⊆T ∧ (x,(0:Fin 4))∈T ∧
      (x+residue n k,(0:Fin 4))∈T ∧ TreeNetwork T (length k:ℝ) := by
  have h0:=axisEdges_network (integerPoint x k 0) 0 (k 0)
  have h1:=axisEdges_network (integerPoint x k 1) 1 (k 1)
  have h2:=axisEdges_network (integerPoint x k 2) 2 (k 2)
  have h3:=axisEdges_network (integerPoint x k 3) 3 (k 3)
  have he0 : integerPoint x k 0+k 0 • step (0:Fin 4)=integerPoint x k 1 := integerPoint_step x k 0
  rw [he0] at h0
  have he1 : integerPoint x k 1+k 1 • step (1:Fin 4)=integerPoint x k 2 := integerPoint_step x k 1
  rw [he1] at h1
  have he2 : integerPoint x k 2+k 2 • step (2:Fin 4)=integerPoint x k 3 := integerPoint_step x k 2
  rw [he2] at h2
  have he3 : integerPoint x k 3+k 3 • step (3:Fin 4)=integerPoint x k 4 := integerPoint_step x k 3
  rw [he3] at h3
  have h:=join_network_covers (join_network_covers (join_network_covers h0 h1) h2) h3
  simpa only [integerConnectorEdges,integerPoint_zero,integerPoint_four,
    length,Fin.sum_univ_four,Nat.cast_add] using h

lemma integerPoint_centered {n : ℕ} (x y : Site 4 n) (r : ℕ) :
    integerPoint x (fun μ=>(y μ-x μ).valMinAbs) r=coordinatePoint x y r := by
  funext μ
  simp only [integerPoint,coordinatePoint]
  split_ifs <;> simp [ZMod.coe_valMinAbs,add_sub_cancel]

lemma integerConnectorEdges_centered {n : ℕ} (x y : Site 4 n) :
    integerConnectorEdges x (fun μ=>(y μ-x μ).valMinAbs)=connectorEdges x y := by
  simp only [integerConnectorEdges,integerPoint_centered,connectorEdges]

lemma connectorEdges_network {n : ℕ} (x y : Site 4 n) :
    ∃T : Finset (Link 4 n),connectorEdges x y⊆T ∧ (x,(0:Fin 4))∈T ∧
      (y,(0:Fin 4))∈T ∧ TreeNetwork T (connectorLength x y:ℝ) := by
  have hh:=integerConnectorEdges_network x (fun μ=>(y μ-x μ).valMinAbs)
  have hr : residue n (fun μ=>(y μ-x μ).valMinAbs)=y-x := by
    funext μ
    exact ZMod.coe_valMinAbs _
  simpa only [integerConnectorEdges_centered,hr,add_sub_cancel,length,connectorLength] using hh

lemma support_network {n : ℕ} (p : Plaquette 4 n) :
    ∃T : Finset (Link 4 n),support p⊆T ∧ (p.1,(0:Fin 4))∈T ∧
      (p.1,(0:Fin 4))∈T ∧ TreeNetwork T 4 := by
  refine ⟨insert (p.1,0) (support p),subset_insert _ _,by simp,by simp,?_⟩
  apply TreeNetwork.enlarge (TreeNetwork.star (p.1,(0:Fin 4)) (support p))
  calc
    (∑e∈support p,dist ((p.1,(0:Fin 4)):Link 4 n) e) ≤ ∑_e∈support p,(1:ℝ) := by
      apply sum_le_sum
      intro e he
      rw [dist_comm]
      exact support_distance_le_one p e he
    _ = (support p).card := by simp
    _ ≤ 4 := by exact_mod_cast card_support_le p

lemma integerBasedEdges_network {n : ℕ} (p : Plaquette 4 n) (k : Fin 4 → ℤ) :
    ∃T : Finset (Link 4 n),integerBasedEdges p k⊆T ∧ (p.1,(0:Fin 4))∈T ∧
      (p.1,(0:Fin 4))∈T ∧ TreeNetwork T (length k+4:ℝ) := by
  obtain ⟨T,hT,hx,hy,ht⟩:=join_network_covers
    (integerConnectorEdges_network p.1 k) (support_network (p.1+residue n k,p.2))
  exact ⟨T,hT,hx,hx,ht⟩

lemma basedEdges_network {n : ℕ} (x : Site 4 n) (p : Plaquette 4 n) :
    ∃T : Finset (Link 4 n),basedEdges x p⊆T ∧ (x,(0:Fin 4))∈T ∧
      (x,(0:Fin 4))∈T ∧ TreeNetwork T (connectorLength x p.1+4:ℝ) := by
  obtain ⟨T,hT,hx,hy,ht⟩:=join_network_covers (connectorEdges_network x p.1) (support_network p)
  exact ⟨T,hT,hx,hx,ht⟩

lemma windingEdges_network {n : ℕ} (p : Plaquette 4 n) (k : Fin 4 → ℤ) :
    ∃T : Finset (Link 4 n),windingEdges p k⊆T ∧ (p.1,(0:Fin 4))∈T ∧
      (p.1,(0:Fin 4))∈T ∧ TreeNetwork T (2*length k+8:ℝ) := by
  obtain ⟨T,hT,hx,hy,ht⟩:=join_network_covers (integerBasedEdges_network p k)
    (basedEdges_network p.1 (p.1+residue n k,p.2))
  refine ⟨T,hT,hx,hy,TreeNetwork.enlarge ht ?_⟩
  have hc : (connectorLength p.1 (p.1+residue n k):ℝ)≤(length k:ℝ) := by
    exact_mod_cast shortLength_le p.1 k
  linarith only [hc]

lemma treeLength_windingEdges {n : ℕ} (p : Plaquette 4 n) (k : Fin 4 → ℤ) :
    treeLength (windingEdges p k)≤2*length k+8 := by
  obtain ⟨T,hT,_,_,ht⟩:=windingEdges_network p k
  exact treeLength_le_of_network hT ht

def windingPairEdges {n : ℕ} (p : Plaquette 4 n) (k h : Fin 4 → ℤ) : Finset (Link 4 n) :=
  windingEdges p k ∪ windingEdges p h

lemma card_windingPairEdges_le {n : ℕ} (p : Plaquette 4 n) (k h : Fin 4 → ℤ) :
    (windingPairEdges p k h).card≤2*length k+2*length h+16 := by
  have hh:=(card_union_le (windingEdges p k) (windingEdges p h)).trans
    (Nat.add_le_add (card_windingEdges_le p k) (card_windingEdges_le p h))
  change (windingPairEdges p k h).card≤(2*length k+8)+(2*length h+8) at hh
  omega

lemma windingPairEdges_network {n : ℕ} (p : Plaquette 4 n) (k h : Fin 4 → ℤ) :
    ∃T : Finset (Link 4 n),windingPairEdges p k h⊆T ∧ (p.1,(0:Fin 4))∈T ∧
      (p.1,(0:Fin 4))∈T ∧ TreeNetwork T (2*length k+2*length h+16:ℝ) := by
  simpa only [windingPairEdges,show (2*(length k:ℝ)+8)+(2*(length h:ℝ)+8)=
    2*length k+2*length h+16 by ring] using
    join_network_covers (windingEdges_network p k) (windingEdges_network p h)

lemma treeLength_windingPairEdges {n : ℕ} (p : Plaquette 4 n) (k h : Fin 4 → ℤ) :
    treeLength (windingPairEdges p k h)≤2*length k+2*length h+16 := by
  obtain ⟨T,hT,_,_,ht⟩:=windingPairEdges_network p k h
  exact treeLength_le_of_network hT ht

lemma windingPairEdges_translate {n : ℕ} (a : Site 4 n) (p : Plaquette 4 n) (k h : Fin 4 → ℤ) :
    windingPairEdges (a+p.1,p.2) k h=(windingPairEdges p k h).image (translateLink a) := by
  simp only [windingPairEdges,windingEdges_translate,image_union]

def midpointTerm {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n)
    (b : Bool) (k : Fin 4 → ℤ) : ℍ :=
  (1/2:ℝ) • (realCoefficient j p.2.1.1 p.2.1.2 b k •
    WilsonKineticCompletion.chord (integerBased U p k)+
      realCoefficient j p.2.1.1 p.2.1.2 b k • WilsonKineticCompletion.chord (shortBased U p k))

def windingPairTerm {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n)
    (b : Bool) (k h : Fin 4 → ℤ) : ℝ :=
  ⟪midpointTerm j U p b k,windingTerm j U p b h⟫_ℝ

lemma midpointTerm_depends {n : ℕ} (j : ℕ) (U W : Field n) (p : Plaquette 4 n)
    (b : Bool) (k : Fin 4 → ℤ) (h : ∀e∈windingEdges p k,U e=W e) :
    midpointTerm j U p b k=midpointTerm j W p b k := by
  have hi:=integerBased_depends U W p k (fun e he=>h e (mem_union_left _ he))
  have hs:=basedPlaquette_depends U W p.1 (p.1+residue n k,p.2)
    (fun e he=>h e (mem_union_right _ he))
  simp only [midpointTerm,shortBased,hi,hs]

lemma windingPairTerm_depends {n : ℕ} (j : ℕ) (U W : Field n) (p : Plaquette 4 n)
    (b : Bool) (k h : Fin 4 → ℤ) (hs : ∀e∈windingPairEdges p k h,U e=W e) :
    windingPairTerm j U p b k h=windingPairTerm j W p b k h := by
  rw [windingPairTerm,windingPairTerm,
    midpointTerm_depends j U W p b k (fun e he=>hs e (mem_union_left _ he)),
    windingTerm_depends j U W p b h (fun e he=>hs e (mem_union_right _ he))]

lemma windingPairTerm_zero_of_length {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n)
    (b : Bool) (k h : Fin 4 → ℤ) (hh : 2*length h<n+3) :
    windingPairTerm j U p b k h=0 := by
  simp only [windingPairTerm,windingTerm_zero_of_length j U p b h hh,inner_zero_right]

lemma windingPairTerm_ne_zero_has_winding {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n)
    (b : Bool) (k h : Fin 4 → ℤ) (hne : windingPairTerm j U p b k h≠0) :
    ∃i : Fin 4,∃w : ℤ,w≠0 ∧ windingDisplacement n h i=(n+3:ℤ)*w := by
  apply windingTerm_ne_zero_has_winding j U p b h
  intro he
  apply hne
  simp only [windingPairTerm,he,inner_zero_right]

lemma norm_midpointTerm_le {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n)
    (b : Bool) (k : Fin 4 → ℤ) :
    ‖midpointTerm j U p b k‖≤2*‖factorCoefficient j p.2.1.1 p.2.1.2 k‖ := by
  have hi:=norm_integerTerm_le j U p b k
  have hs : ‖realCoefficient j p.2.1.1 p.2.1.2 b k • WilsonKineticCompletion.chord (shortBased U p k)‖≤
      2*‖factorCoefficient j p.2.1.1 p.2.1.2 k‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul (abs_realCoefficient_le _ _ _ _ _) (norm_chord_le_two _)
      (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
  unfold midpointTerm
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  have hn:=norm_add_le
    (realCoefficient j p.2.1.1 p.2.1.2 b k • WilsonKineticCompletion.chord (integerBased U p k))
    (realCoefficient j p.2.1.1 p.2.1.2 b k • WilsonKineticCompletion.chord (shortBased U p k))
  linarith only [hn,hi,hs]

lemma norm_windingPairTerm_le {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n)
    (b : Bool) (k h : Fin 4 → ℤ) :
    ‖windingPairTerm j U p b k h‖≤8*‖factorCoefficient j p.2.1.1 p.2.1.2 k‖*
      ‖factorCoefficient j p.2.1.1 p.2.1.2 h‖ := by
  apply (norm_inner_le_norm _ _).trans
  have hh:=mul_le_mul (norm_midpointTerm_le j U p b k) (norm_windingTerm_le j U p b h)
    (norm_nonneg _) (by positivity : (0:ℝ)≤2*‖factorCoefficient j p.2.1.1 p.2.1.2 k‖)
  nlinarith only [hh]

lemma hasSum_midpointTerm {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) :
    HasSum (midpointTerm j U p b) ((1/2:ℝ) • (integerRow j U p b+row j U p b)) := by
  exact ((summable_integerRow j U p b).hasSum.add (hasSum_shortRow j U p b)).const_smul (1/2:ℝ)

lemma summable_windingPairTerm {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) :
    Summable (fun q : (Fin 4 → ℤ)×(Fin 4 → ℤ)=>windingPairTerm j U p b q.1 q.2) := by
  have hc:=(summable_factorCoefficient j p.2.1.1 p.2.1.2).norm
  have hs:=(hc.mul_of_nonneg hc (fun k=>norm_nonneg _) (fun h=>norm_nonneg _)).mul_left 8
  apply Summable.of_norm_bounded hs
  intro q
  simpa only [mul_assoc] using norm_windingPairTerm_le j U p b q.1 q.2

lemma hasSum_windingPairTerm {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) :
    HasSum (fun q : (Fin 4 → ℤ)×(Fin 4 → ℤ)=>windingPairTerm j U p b q.1 q.2)
      ⟪(1/2:ℝ) • (integerRow j U p b+row j U p b),windingRow j U p b⟫_ℝ := by
  have hw : HasSum (windingTerm j U p b) (windingRow j U p b) := by
    simpa only [windingRow_eq] using hasSum_windingTerm j U p b
  have hf (k : Fin 4 → ℤ) : HasSum (fun h=>windingPairTerm j U p b k h)
      ⟪midpointTerm j U p b k,windingRow j U p b⟫_ℝ :=
    hw.mapL (innerSL ℝ (midpointTerm j U p b k))
  have ho:=(hasSum_midpointTerm j U p b).mapL ((innerSL ℝ (E:=ℍ)).flip (windingRow j U p b))
  have hs:=(summable_windingPairTerm j U p b).hasSum
  have hh:=HasSum.prod_fiberwise hs hf
  have he : (∑'q : (Fin 4 → ℤ)×(Fin 4 → ℤ),windingPairTerm j U p b q.1 q.2)=
      ⟪(1/2:ℝ) • (integerRow j U p b+row j U p b),windingRow j U p b⟫_ℝ := hh.unique ho
  rw [he] at hs
  exact hs

lemma tsum_windingPairTerm {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) :
    (∑'q : (Fin 4 → ℤ)×(Fin 4 → ℤ),windingPairTerm j U p b q.1 q.2)=
      ⟪row j U p b,windingRow j U p b⟫_ℝ+(1/2:ℝ)*‖windingRow j U p b‖^2 := by
  rw [(hasSum_windingPairTerm j U p b).tsum_eq]
  have hi : integerRow j U p b=row j U p b+windingRow j U p b := by
    rw [windingRow_eq]
    abel
  rw [hi]
  simp only [real_inner_smul_left,inner_add_left,real_inner_self_eq_norm_sq]
  ring

theorem kineticHolonomyTerm_eq_pairSum {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) :
    kineticHolonomyTerm j U p=
      (∑'q : (Fin 4 → ℤ)×(Fin 4 → ℤ),windingPairTerm j U p false q.1 q.2)+
      ∑'q : (Fin 4 → ℤ)×(Fin 4 → ℤ),windingPairTerm j U p true q.1 q.2 := by
  rw [tsum_windingPairTerm,tsum_windingPairTerm,kineticHolonomyTerm_gram]
  ring

lemma midpointTerm_gauge {n : ℕ} (j : ℕ) (g : Site 4 n → SU2) (U : Field n)
    (p : Plaquette 4 n) (b : Bool) (k : Fin 4 → ℤ) :
    midpointTerm j (gaugeAct g U) p b k=
      SU2WilsonAveragedKernel.frame (g p.1) (g p.1) (midpointTerm j U p b k) := by
  simp only [midpointTerm,shortBased,integerBased_gauge,basedPlaquette_gauge,
    WilsonKineticCompletion.conjugate_chord,map_smul,map_add]

lemma windingTerm_gauge {n : ℕ} (j : ℕ) (g : Site 4 n → SU2) (U : Field n)
    (p : Plaquette 4 n) (b : Bool) (k : Fin 4 → ℤ) :
    windingTerm j (gaugeAct g U) p b k=
      SU2WilsonAveragedKernel.frame (g p.1) (g p.1) (windingTerm j U p b k) := by
  simp only [windingTerm,shortBased,integerBased_gauge,basedPlaquette_gauge,
    WilsonKineticCompletion.conjugate_chord,map_smul,map_sub]

lemma windingPairTerm_gauge {n : ℕ} (j : ℕ) (g : Site 4 n → SU2) (U : Field n)
    (p : Plaquette 4 n) (b : Bool) (k h : Fin 4 → ℤ) :
    windingPairTerm j (gaugeAct g U) p b k h=windingPairTerm j U p b k h := by
  simp only [windingPairTerm,midpointTerm_gauge,windingTerm_gauge,
    (SU2WilsonAveragedKernel.frame (g p.1) (g p.1)).inner_map_map]

@[fun_prop] lemma continuous_windingPairTerm {n : ℕ} (j : ℕ) (p : Plaquette 4 n)
    (b : Bool) (k h : Fin 4 → ℤ) : Continuous (fun U : Field n=>windingPairTerm j U p b k h) := by
  unfold windingPairTerm midpointTerm windingTerm shortBased
  fun_prop

def windingPairInteraction {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (b : Bool)
    (k h : Fin 4 → ℤ) : C(Field n,ℝ) := ⟨fun U=>windingPairTerm j U p b k h,
      continuous_windingPairTerm j p b k h⟩

lemma norm_windingPairInteraction_le {n : ℕ} (j : ℕ) (p : Plaquette 4 n)
    (b : Bool) (k h : Fin 4 → ℤ) :
    ‖windingPairInteraction j p b k h‖≤8*‖factorCoefficient j p.2.1.1 p.2.1.2 k‖*
      ‖factorCoefficient j p.2.1.1 p.2.1.2 h‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro U
  exact norm_windingPairTerm_le j U p b k h

lemma windingPairInteraction_zero_of_length {n : ℕ} (j : ℕ) (p : Plaquette 4 n)
    (b : Bool) (k h : Fin 4 → ℤ) (hh : 2*length h<n+3) :
    windingPairInteraction j p b k h=0 := by
  ext U
  exact windingPairTerm_zero_of_length j U p b k h hh

def windingPairCost (k h : Fin 4 → ℤ) : ℕ := 2*length k+2*length h+16

lemma windingPair_weight_le {n : ℕ} (p : Plaquette 4 n) (k h : Fin 4 → ℤ)
    {ε : ℝ} (hε : 0≤ε) :
    Real.exp (2*ε*((windingPairEdges p k h).card+treeLength (windingPairEdges p k h)))≤
      Real.exp (4*ε*(windingPairCost k h:ℝ)) := by
  have hc : ((windingPairEdges p k h).card:ℝ)≤(windingPairCost k h:ℝ) := by
    exact_mod_cast card_windingPairEdges_le p k h
  have ht : treeLength (windingPairEdges p k h)≤(windingPairCost k h:ℝ) := by
    simpa only [windingPairCost,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using treeLength_windingPairEdges p k h
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_nonneg hε (sub_nonneg.mpr hc),mul_nonneg hε (sub_nonneg.mpr ht)]

private lemma pairCost_power_le (k h : Fin 4 → ℤ) (r : ℕ) :
    (windingPairCost k h:ℝ)^r≤ integerResponseOrder r*
      Real.exp (rotationRadius*(windingPairCost k h:ℝ)) := by
  have hp:=(div_le_iff₀ (Nat.cast_pos.mpr r.factorial_pos : (0:ℝ)<r.factorial)).mp
    (Real.pow_div_factorial_le_exp (rotationRadius*(windingPairCost k h:ℝ))
      (mul_nonneg rotationRadius_pos.le (Nat.cast_nonneg _)) r)
  rw [mul_pow] at hp
  unfold integerResponseOrder
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos rotationRadius_pos r)).mpr
  nlinarith only [hp]

lemma windingPairCost_weighted_power (k h : Fin 4 → ℤ) (r : ℕ)
    {ε : ℝ} (hε : ε≤factorDecayRate/1024) :
    Real.exp (4*ε*(windingPairCost k h:ℝ))*(windingPairCost k h:ℝ)^r≤
      integerResponseOrder r*Real.exp (3*factorDecayRate/16)*
        Real.exp ((3*factorDecayRate/128)*((length k:ℝ)+(length h:ℝ))) := by
  have hM : 0≤(windingPairCost k h:ℝ) := Nat.cast_nonneg _
  have he : 4*ε*(windingPairCost k h:ℝ)≤(factorDecayRate/256)*(windingPairCost k h:ℝ) := by
    nlinarith only [mul_nonneg hM (sub_nonneg.mpr hε)]
  have hm:=mul_le_mul (Real.exp_le_exp.mpr he) (pairCost_power_le k h r)
    (pow_nonneg hM _) (Real.exp_pos _).le
  apply hm.trans_eq
  calc
    _ = integerResponseOrder r*Real.exp ((factorDecayRate/256+rotationRadius)*(windingPairCost k h:ℝ)) := by
      rw [add_mul,Real.exp_add]
      ring
    _ = _ := by
      have hx : (factorDecayRate/256+rotationRadius)*(windingPairCost k h:ℝ)=
          3*factorDecayRate/16+(3*factorDecayRate/128)*((length k:ℝ)+(length h:ℝ)) := by
        unfold rotationRadius windingPairCost
        push_cast
        ring
      rw [hx,Real.exp_add,mul_assoc]

lemma windingPairCost_weighted_tail (k h : Fin 4 → ℤ) (r N : ℕ)
    {ε : ℝ} (hε : ε≤factorDecayRate/1024) (hN : N≤length h) :
    Real.exp (4*ε*(windingPairCost k h:ℝ))*(windingPairCost k h:ℝ)^r≤
      integerResponseOrder r*Real.exp (3*factorDecayRate/16)*Real.exp (-(factorDecayRate/16)*(N:ℝ))*
        (Real.exp ((factorDecayRate/8)*(length k:ℝ))*Real.exp ((factorDecayRate/8)*(length h:ℝ))) := by
  apply (windingPairCost_weighted_power k h r hε).trans
  have hNc : (N:ℝ)≤(length h:ℝ) := by exact_mod_cast hN
  have hη:=factorDecayRate_pos.le
  have hx : (3*factorDecayRate/128)*((length k:ℝ)+(length h:ℝ))≤
      -(factorDecayRate/16)*(N:ℝ)+(factorDecayRate/8)*(length k:ℝ)+(factorDecayRate/8)*(length h:ℝ) := by
    nlinarith only [mul_nonneg hη (Nat.cast_nonneg (length k): (0:ℝ)≤length k),
      mul_nonneg hη (Nat.cast_nonneg (length h): (0:ℝ)≤length h),
      mul_le_mul_of_nonneg_left hNc hη]
  have hh:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx)
    (show 0≤ integerResponseOrder r*Real.exp (3*factorDecayRate/16) by positivity [integerResponseOrder_pos r])
  simpa only [Real.exp_add,mul_assoc] using hh

lemma windingPair_translation_count {n : ℕ} (pl : Plane 4) (k h : Fin 4 → ℤ) (e : Link 4 n) :
    (∑x : Site 4 n,if e∈windingPairEdges (x,pl) k h then (1:ℝ) else 0)≤(windingPairCost k h:ℝ) := by
  have ht (x : Site 4 n) : windingPairEdges (x,pl) k h=
      (windingPairEdges ((0:Site 4 n),pl) k h).image (translateLink x) := by
    simpa only [add_zero] using windingPairEdges_translate x ((0:Site 4 n),pl) k h
  have hc:=sum_translation_incidence_le (windingPairEdges ((0:Site 4 n),pl) k h) e
  simp only [←ht] at hc
  have hb : ((windingPairEdges ((0:Site 4 n),pl) k h).card:ℝ)≤(windingPairCost k h:ℝ) := by
    exact_mod_cast card_windingPairEdges_le ((0:Site 4 n),pl) k h
  exact hc.trans hb

def windingSupportBudget (r : ℕ) : ℝ :=
  96*coefficientBudget^2*integerResponseOrder (r+1)*Real.exp (7*factorDecayRate/32)

lemma windingPair_plane_majorant {n : ℕ} (j : ℕ) (pl : Plane 4)
    (k h : Fin 4 → ℤ) (e : Link 4 n) (r : ℕ) {ε : ℝ}
    (hε0 : 0≤ε) (hε : ε≤factorDecayRate/1024) (v : Site 4 n → ℝ)
    (hv : ∀x,v x≤8*‖factorCoefficient j pl.1.1 pl.1.2 k‖*‖factorCoefficient j pl.1.1 pl.1.2 h‖*
      (windingPairCost k h:ℝ)^r)
    (hz : 2*length h<n+3 → ∀x,v x=0) :
    (∑x : Site 4 n,if e∈windingPairEdges (x,pl) k h then
      Real.exp (2*ε*((windingPairEdges (x,pl) k h).card+treeLength (windingPairEdges (x,pl) k h)))*v x else 0)≤
      (8*integerResponseOrder (r+1)*Real.exp (3*factorDecayRate/16))*
        Real.exp (-(factorDecayRate/16)*(((n+3)/2:ℕ):ℝ))*
          ((Real.exp ((factorDecayRate/8)*(length k:ℝ))*‖factorCoefficient j pl.1.1 pl.1.2 k‖)*
            (Real.exp ((factorDecayRate/8)*(length h:ℝ))*‖factorCoefficient j pl.1.1 pl.1.2 h‖)) := by
  by_cases hN : (n+3)/2≤length h
  · let M : ℝ := windingPairCost k h
    let C : ℝ := 8*‖factorCoefficient j pl.1.1 pl.1.2 k‖*‖factorCoefficient j pl.1.1 pl.1.2 h‖
    let A : ℝ := Real.exp (4*ε*M)*M^r*C
    have hA : 0≤A := by dsimp [A,C,M];positivity
    have hC : 0≤C := by dsimp [C];positivity
    have hpoint (x : Site 4 n) :
        Real.exp (2*ε*((windingPairEdges (x,pl) k h).card+treeLength (windingPairEdges (x,pl) k h)))*v x≤A := by
      calc
        _ ≤ Real.exp (2*ε*((windingPairEdges (x,pl) k h).card+treeLength (windingPairEdges (x,pl) k h)))*(C*M^r) :=
          mul_le_mul_of_nonneg_left (hv x) (Real.exp_pos _).le
        _ ≤ Real.exp (4*ε*M)*(C*M^r) :=
          mul_le_mul_of_nonneg_right (windingPair_weight_le (x,pl) k h hε0) (by positivity)
        _ = A := by dsimp only [A];ring
    have hsum : (∑x : Site 4 n,if e∈windingPairEdges (x,pl) k h then
        Real.exp (2*ε*((windingPairEdges (x,pl) k h).card+treeLength (windingPairEdges (x,pl) k h)))*v x else 0)≤M*A := by
      calc
        _ ≤ ∑x : Site 4 n,(if e∈windingPairEdges (x,pl) k h then (1:ℝ) else 0)*A := by
          apply Finset.sum_le_sum
          intro x _
          split_ifs <;> simp only [one_mul,zero_mul,le_refl]
          exact hpoint x
        _ = (∑x : Site 4 n,if e∈windingPairEdges (x,pl) k h then (1:ℝ) else 0)*A := (Finset.sum_mul _ _ _).symm
        _ ≤ M*A := mul_le_mul_of_nonneg_right (windingPair_translation_count pl k h e) hA
    apply hsum.trans
    calc
      M*A = C*(Real.exp (4*ε*M)*M^(r+1)) := by dsimp only [A];rw [pow_succ];ring
      _ ≤ C*(integerResponseOrder (r+1)*Real.exp (3*factorDecayRate/16)*
          Real.exp (-(factorDecayRate/16)*(((n+3)/2:ℕ):ℝ))*
            (Real.exp ((factorDecayRate/8)*(length k:ℝ))*Real.exp ((factorDecayRate/8)*(length h:ℝ)))) :=
        mul_le_mul_of_nonneg_left (windingPairCost_weighted_tail k h (r+1) ((n+3)/2) hε hN) hC
      _ = _ := by dsimp only [C];ring
  · simp only [hz (by omega),mul_zero,ite_self,Finset.sum_const_zero]
    positivity [integerResponseOrder_pos (r+1)]

lemma plane_windingPair_rooted_majorant {n : ℕ} (j : ℕ) (pl : Plane 4)
    (e : Link 4 n) (r : ℕ) {ε : ℝ} (hε0 : 0≤ε) (hε : ε≤factorDecayRate/1024)
    (v : ((Fin 4 → ℤ)×(Fin 4 → ℤ)) → Site 4 n → ℝ)
    (hv0 : ∀q x,0≤v q x)
    (hv : ∀q x,v q x≤8*‖factorCoefficient j pl.1.1 pl.1.2 q.1‖*‖factorCoefficient j pl.1.1 pl.1.2 q.2‖*
      (windingPairCost q.1 q.2:ℝ)^r)
    (hz : ∀q,2*length q.2<n+3 → ∀x,v q x=0) :
    (∑'q : (Fin 4 → ℤ)×(Fin 4 → ℤ),∑x : Site 4 n,
      if e∈windingPairEdges (x,pl) q.1 q.2 then
        Real.exp (2*ε*((windingPairEdges (x,pl) q.1 q.2).card+
          treeLength (windingPairEdges (x,pl) q.1 q.2)))*v q x else 0)≤
      8*coefficientBudget^2*integerResponseOrder (r+1)*Real.exp (3*factorDecayRate/16)*
        Real.exp (-(factorDecayRate/16)*(((n+3)/2:ℕ):ℝ)) := by
  let a (k : Fin 4 → ℤ) : ℝ := Real.exp ((factorDecayRate/8)*(length k:ℝ))*‖factorCoefficient j pl.1.1 pl.1.2 k‖
  have ha : Summable a := summable_factorCoefficient_weighted j pl.1.1 pl.1.2
  have ha0 (k : Fin 4 → ℤ) : 0≤a k := by dsimp [a];positivity
  have hprod := ha.mul_of_nonneg ha ha0 ha0
  let C : ℝ := (8*integerResponseOrder (r+1)*Real.exp (3*factorDecayRate/16))*
    Real.exp (-(factorDecayRate/16)*(((n+3)/2:ℕ):ℝ))
  have hC : 0≤C := by dsimp [C];positivity [integerResponseOrder_pos (r+1)]
  have hs : Summable (fun q : (Fin 4 → ℤ)×(Fin 4 → ℤ) => ∑x : Site 4 n,
      if e∈windingPairEdges (x,pl) q.1 q.2 then
        Real.exp (2*ε*((windingPairEdges (x,pl) q.1 q.2).card+
          treeLength (windingPairEdges (x,pl) q.1 q.2)))*v q x else 0) := by
    apply Summable.of_nonneg_of_le (f := fun q => C*(a q.1*a q.2))
    · intro q
      apply Finset.sum_nonneg
      intro x _
      split_ifs
      · exact mul_nonneg (Real.exp_pos _).le (hv0 q x)
      · exact le_rfl
    · intro q
      exact windingPair_plane_majorant j pl q.1 q.2 e r hε0 hε (v q) (hv q) (hz q)
    · exact hprod.mul_left C
  have hsq : (∑'k,a k)^2≤coefficientBudget^2 := by
    have hh := mul_self_le_mul_self (tsum_nonneg ha0) (tsum_factorCoefficient_weighted_le j pl.1.1 pl.1.2)
    simpa only [pow_two] using hh
  calc
    _ ≤ ∑'q : (Fin 4 → ℤ)×(Fin 4 → ℤ),C*(a q.1*a q.2) :=
      Summable.tsum_le_tsum (fun q => windingPair_plane_majorant j pl q.1 q.2 e r hε0 hε (v q) (hv q) (hz q)) hs (hprod.mul_left C)
    _ = C*((∑'k,a k)^2) := by rw [tsum_mul_left,←ha.tsum_mul_tsum ha hprod,pow_two]
    _ ≤ C*coefficientBudget^2 := mul_le_mul_of_nonneg_left hsq hC
    _ = _ := by dsimp only [C];ring

lemma windingPair_rooted_majorant {n : ℕ} (j : ℕ) (e : Link 4 n) (r : ℕ)
    {ε : ℝ} (hε0 : 0≤ε) (hε : ε≤factorDecayRate/1024)
    (v : Plane 4 → Bool → ((Fin 4 → ℤ)×(Fin 4 → ℤ)) → Site 4 n → ℝ)
    (hv0 : ∀pl b q x,0≤v pl b q x)
    (hv : ∀pl b q x,v pl b q x≤8*‖factorCoefficient j pl.1.1 pl.1.2 q.1‖*‖factorCoefficient j pl.1.1 pl.1.2 q.2‖*
      (windingPairCost q.1 q.2:ℝ)^r)
    (hz : ∀pl b q,2*length q.2<n+3 → ∀x,v pl b q x=0) :
    (∑pl : Plane 4,∑b : Bool,∑'q : (Fin 4 → ℤ)×(Fin 4 → ℤ),∑x : Site 4 n,
      if e∈windingPairEdges (x,pl) q.1 q.2 then
        Real.exp (2*ε*((windingPairEdges (x,pl) q.1 q.2).card+
          treeLength (windingPairEdges (x,pl) q.1 q.2)))*v pl b q x else 0)≤
      windingSupportBudget r*Real.exp (-factorDecayRate*(n+3:ℝ)/32) := by
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun pl _ => Finset.sum_le_sum (s:=Finset.univ)
    (fun b _ => plane_windingPair_rooted_majorant j pl e r hε0 hε (v pl b) (hv0 pl b) (hv pl b) (hz pl b)))
  have hp : Fintype.card (Plane 4)=6 := by decide
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,hp,nsmul_eq_mul,Nat.cast_ofNat] at hsum
  apply hsum.trans
  have ht := mul_le_mul_of_nonneg_left (windingTail_le_exp n)
    (show 0≤96*coefficientBudget^2*integerResponseOrder (r+1)*Real.exp (3*factorDecayRate/16) by
      positivity [integerResponseOrder_pos (r+1)])
  calc
    _ = (96*coefficientBudget^2*integerResponseOrder (r+1)*Real.exp (3*factorDecayRate/16))*
        Real.exp (-(factorDecayRate/16)*(((n+3)/2:ℕ):ℝ)) := by ring
    _ ≤ _ := ht
    _ = _ := by
      unfold windingSupportBudget
      rw [show Real.exp (7*factorDecayRate/32)=Real.exp (3*factorDecayRate/16)*Real.exp (factorDecayRate/32) from by
        rw [←Real.exp_add];congr 1;ring]
      rw [show -(factorDecayRate/32)*(n+3:ℝ)= -factorDecayRate*(n+3:ℝ)/32 by ring]
      ring




open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedPaths SU2WilsonBlockIntegration SU2WilsonAveragedBlock
open WilsonKineticReference WilsonKineticLocality WilsonOrderedLie
open Mettapedia.Analysis.ExponentialLattice
open scoped Quaternion InnerProductSpace

def walkWord {n : ℕ} (x : Site 4 n) : List (Fin 4) → List (Factor (Link 4 n))
  | [] => []
  | μ::ds => .link (x,μ) false :: walkWord (x+step μ) ds

lemma wordValue_walkWord {n : ℕ} (U : Field n) (x : Site 4 n) (ds : List (Fin 4)) :
    wordValue U (walkWord x ds)=quaternion (walk U x ds) := by
  induction ds generalizing x with
  | nil => simp [walkWord,walk,wordValue]
  | cons μ ds ih => simp [walkWord,walk,wordValue,factorValue,quaternion_mul,ih]

lemma degree_walkWord {n : ℕ} (x : Site 4 n) (ds : List (Fin 4)) :
    degree (walkWord x ds)=ds.length := by
  induction ds generalizing x with
  | nil => rfl
  | cons μ ds ih => simp [walkWord,degree,ih]

def axisWord {n : ℕ} (x : Site 4 n) (μ : Fin 4) (z : ℤ) : List (Factor (Link 4 n)) :=
  if z<0 then starWord (walkWord (x+z • step μ) (List.replicate z.natAbs μ))
    else walkWord x (List.replicate z.natAbs μ)

lemma wordValue_axisWord {n : ℕ} (U : Field n) (x : Site 4 n) (μ : Fin 4) (z : ℤ) :
    wordValue U (axisWord x μ z)=quaternion (axisTransport U x μ z) := by
  unfold axisWord axisTransport
  split_ifs <;> simp only [wordValue_star,wordValue_walkWord,SU2WilsonAveragedLinearization.quaternion_inv_star]

lemma degree_axisWord {n : ℕ} (x : Site 4 n) (μ : Fin 4) (z : ℤ) :
    degree (axisWord x μ z)=z.natAbs := by
  unfold axisWord
  split_ifs <;> simp [degree_walkWord]

def integerConnectorWord {n : ℕ} (x : Site 4 n) (k : Fin 4 → ℤ) : List (Factor (Link 4 n)) :=
  axisWord (integerPoint x k 0) 0 (k 0) ++ axisWord (integerPoint x k 1) 1 (k 1) ++
    axisWord (integerPoint x k 2) 2 (k 2) ++ axisWord (integerPoint x k 3) 3 (k 3)

lemma wordValue_integerConnectorWord {n : ℕ} (U : Field n) (x : Site 4 n) (k : Fin 4 → ℤ) :
    wordValue U (integerConnectorWord x k)=quaternion (integerConnector U x k) := by
  simp only [integerConnectorWord,integerConnector,wordValue_append,wordValue_axisWord,quaternion_mul]

lemma degree_integerConnectorWord {n : ℕ} (x : Site 4 n) (k : Fin 4 → ℤ) :
    degree (integerConnectorWord x k)=length k := by
  simp only [integerConnectorWord,degree_append,degree_axisWord,length,Fin.sum_univ_four]

def shortConnectorWord {n : ℕ} (x y : Site 4 n) : List (Factor (Link 4 n)) :=
  axisWord (coordinatePoint x y 0) 0 (y 0-x 0).valMinAbs ++
  axisWord (coordinatePoint x y 1) 1 (y 1-x 1).valMinAbs ++
  axisWord (coordinatePoint x y 2) 2 (y 2-x 2).valMinAbs ++
  axisWord (coordinatePoint x y 3) 3 (y 3-x 3).valMinAbs

lemma wordValue_shortConnectorWord {n : ℕ} (U : Field n) (x y : Site 4 n) :
    wordValue U (shortConnectorWord x y)=quaternion (WilsonKineticReference.connector U x y) := by
  simp only [shortConnectorWord,WilsonKineticReference.connector,wordValue_append,wordValue_axisWord,quaternion_mul]

lemma degree_shortConnectorWord {n : ℕ} (x y : Site 4 n) :
    degree (shortConnectorWord x y)=connectorLength x y := by
  simp only [shortConnectorWord,degree_append,degree_axisWord,connectorLength,Fin.sum_univ_four]

def holonomyWord {n : ℕ} (p : Plaquette 4 n) : List (Factor (Link 4 n)) :=
  [.link (linkAt p 0) false,.link (linkAt p 1) false,.link (linkAt p 2) true,.link (linkAt p 3) true]

lemma wordValue_holonomyWord {n : ℕ} (U : Field n) (p : Plaquette 4 n) :
    wordValue U (holonomyWord p)=quaternion (holonomy (fun i => U (linkAt p i))) := by
  simp only [holonomyWord,wordValue,factorValue,holonomy,quaternion_mul,mul_one,
    SU2WilsonAveragedLinearization.quaternion_inv_star,mul_assoc]

lemma degree_holonomyWord {n : ℕ} (p : Plaquette 4 n) : degree (holonomyWord p)=4 := rfl

def integerBasedWord {n : ℕ} (p : Plaquette 4 n) (k : Fin 4 → ℤ) : List (Factor (Link 4 n)) :=
  integerConnectorWord p.1 k ++ holonomyWord (p.1+residue n k,p.2) ++ starWord (integerConnectorWord p.1 k)

def shortBasedWord {n : ℕ} (p : Plaquette 4 n) (k : Fin 4 → ℤ) : List (Factor (Link 4 n)) :=
  shortConnectorWord p.1 (p.1+residue n k) ++ holonomyWord (p.1+residue n k,p.2) ++
    starWord (shortConnectorWord p.1 (p.1+residue n k))

lemma wordValue_integerBasedWord {n : ℕ} (U : Field n) (p : Plaquette 4 n) (k : Fin 4 → ℤ) :
    wordValue U (integerBasedWord p k)=quaternion (integerBased U p k) := by
  simp only [integerBasedWord,wordValue_append,wordValue_star,wordValue_integerConnectorWord,wordValue_holonomyWord,
    integerBased,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star,mul_assoc]

lemma wordValue_shortBasedWord {n : ℕ} (U : Field n) (p : Plaquette 4 n) (k : Fin 4 → ℤ) :
    wordValue U (shortBasedWord p k)=quaternion (shortBased U p k) := by
  simp only [shortBasedWord,wordValue_append,wordValue_star,wordValue_shortConnectorWord,wordValue_holonomyWord,
    shortBased,basedPlaquette,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star,mul_assoc]

lemma degree_integerBasedWord {n : ℕ} (p : Plaquette 4 n) (k : Fin 4 → ℤ) :
    degree (integerBasedWord p k)=2*length k+4 := by
  simp [integerBasedWord,degree_integerConnectorWord,degree_holonomyWord]
  omega

lemma degree_shortBasedWord_le {n : ℕ} (p : Plaquette 4 n) (k : Fin 4 → ℤ) :
    degree (shortBasedWord p k)≤2*length k+4 := by
  simp only [shortBasedWord,degree_append,degree_starWord,degree_shortConnectorWord,degree_holonomyWord]
  have h := shortLength_le p.1 k
  omega

def chordPoly {ι : Type*} (w : List (Factor ι)) : List (List (Factor ι)) := [w,[.const ⟨-1,by simp⟩]]

lemma polyValue_chordPoly {ι : Type*} (U : ι → SU2) (w : List (Factor ι)) :
    polyValue U (chordPoly w)=wordValue U w-1 := by simp [chordPoly,polyValue,wordValue,factorValue,sub_eq_add_neg]

lemma degree_chordPoly {ι : Type*} (w : List (Factor ι)) (L : ℕ) (hw : degree w≤L) :
    ∀v∈chordPoly w,degree v≤L := by
  intro v hv
  simp only [chordPoly,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl
  · exact hw
  · exact Nat.zero_le _

def windingPairPoly {n : ℕ} (p : Plaquette 4 n) (k h : Fin 4 → ℤ) : List (List (Factor (Link 4 n))) :=
  mulPoly (chordPoly (integerBasedWord p k) ++ chordPoly (shortBasedWord p k))
    (starPoly (chordPoly (integerBasedWord p h) ++ negPoly (chordPoly (shortBasedWord p h))))

lemma length_windingPairPoly {n : ℕ} (p : Plaquette 4 n) (k h : Fin 4 → ℤ) :
    (windingPairPoly p k h).length=16 := by simp [windingPairPoly,chordPoly]

lemma degree_windingPairPoly {n : ℕ} (p : Plaquette 4 n) (k h : Fin 4 → ℤ) :
    ∀w∈windingPairPoly p k h,degree w≤windingPairCost k h := by
  have hi (v : Fin 4 → ℤ) := degree_chordPoly (integerBasedWord p v) (2*length v+4)
    (degree_integerBasedWord p v).le
  have hs (v : Fin 4 → ℤ) := degree_chordPoly (shortBasedWord p v) (2*length v+4)
    (degree_shortBasedWord_le p v)
  intro w hw
  have hh := degree_mulPoly (p:=chordPoly (integerBasedWord p k) ++ chordPoly (shortBasedWord p k))
    (q:=starPoly (chordPoly (integerBasedWord p h) ++ negPoly (chordPoly (shortBasedWord p h))))
    (L:=2*length k+4) (M:=2*length h+4)
    (fun v hv => by rcases List.mem_append.mp hv with hv|hv;exact hi k v hv;exact hs k v hv)
    (degree_starPoly (fun v hv => by
      rcases List.mem_append.mp hv with hv|hv
      · exact hi h v hv
      · exact degree_negPoly (hs h) v hv)) w hw
  unfold windingPairCost
  omega

lemma windingPairTerm_eq_poly {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool)
    (k h : Fin 4 → ℤ) :
    windingPairTerm j U p b k h=
      ((1/2:ℝ)*realCoefficient j p.2.1.1 p.2.1.2 b k*realCoefficient j p.2.1.1 p.2.1.2 b h)*
        (polyValue U (windingPairPoly p k h)).re := by
  simp only [windingPairPoly,polyValue_mul,polyValue_append,polyValue_star,polyValue_neg,polyValue_chordPoly,
    wordValue_integerBasedWord,wordValue_shortBasedWord,windingPairTerm,midpointTerm,windingTerm,
    WilsonKineticCompletion.chord,inner_smul_left,inner_smul_right,inner_add_left,inner_sub_right,
    starRingEnd_apply,star_trivial]
  simp only [Quaternion.inner_def]
  simp only [star_add,star_sub,star_neg,star_one,mul_add,mul_sub,add_mul,sub_mul,one_mul,mul_one,mul_neg,Quaternion.re_add,Quaternion.re_sub,Quaternion.re_neg,Quaternion.re_one]
  ring

lemma continuous_windingPair_response {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (b : Bool)
    (k h : Fin 4 → ℤ) (rs : List (Link 4 n × WilsonKernelOutputResponse.Frame)) :
    Continuous (realResponse (fun U => windingPairTerm j U p b k h) rs) := by
  simp_rw [windingPairTerm_eq_poly]
  rw [realResponse_polyValue]
  exact continuous_const.mul (realCLM.continuous.comp (continuous_polyValue _))

def windingPairResponse {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (b : Bool)
    (k h : Fin 4 → ℤ) (rs : List (Link 4 n × WilsonKernelOutputResponse.Frame)) : C(Field n,ℝ) :=
  ⟨realResponse (fun U => windingPairTerm j U p b k h) rs,continuous_windingPair_response j p b k h rs⟩

lemma norm_windingPairResponse_le {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (b : Bool)
    (k h : Fin 4 → ℤ) (rs : List (Link 4 n × WilsonKernelOutputResponse.Frame)) :
    ‖windingPairResponse j p b k h rs‖ ≤
      8*‖factorCoefficient j p.2.1.1 p.2.1.2 k‖*‖factorCoefficient j p.2.1.1 p.2.1.2 h‖*
        (windingPairCost k h:ℝ)^rs.length := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro U
  change ‖realResponse (fun V => windingPairTerm j V p b k h) rs U‖≤_
  simp_rw [windingPairTerm_eq_poly]
  have hh := norm_realResponse_polyValue_le (windingPairPoly p k h)
    ((1/2:ℝ)*realCoefficient j p.2.1.1 p.2.1.2 b k*realCoefficient j p.2.1.1 p.2.1.2 b h)
    rs (windingPairCost k h) (degree_windingPairPoly p k h) U
  apply hh.trans
  rw [length_windingPairPoly]
  norm_num only [Nat.cast_ofNat]
  have hk := abs_realCoefficient_le j p.2.1.1 p.2.1.2 b k
  have hh := abs_realCoefficient_le j p.2.1.1 p.2.1.2 b h
  have hc : |(1/2:ℝ)*realCoefficient j p.2.1.1 p.2.1.2 b k*realCoefficient j p.2.1.1 p.2.1.2 b h| *16≤
      8*‖factorCoefficient j p.2.1.1 p.2.1.2 k‖*‖factorCoefficient j p.2.1.1 p.2.1.2 h‖ := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    have hx := mul_le_mul hk hh (abs_nonneg _) (norm_nonneg _)
    nlinarith
  exact mul_le_mul_of_nonneg_right hc (by positivity)

lemma windingPairResponse_zero_of_length {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (b : Bool)
    (k h : Fin 4 → ℤ) (rs : List (Link 4 n × WilsonKernelOutputResponse.Frame)) (hh : 2*length h<n+3) :
    windingPairResponse j p b k h rs=0 := by
  ext U
  change realResponse (fun V => windingPairTerm j V p b k h) rs U=0
  simp only [windingPairTerm_zero_of_length j _ p b k h hh,realResponse_zero]

lemma hasDerivAt_windingPairResponse {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (b : Bool)
    (k h : Fin 4 → ℤ) (rs : List (Link 4 n × WilsonKernelOutputResponse.Frame))
    (e : Link 4 n) (a : WilsonKernelOutputResponse.Frame) (U : Field n) :
    HasDerivAt (fun t : ℝ => windingPairResponse j p b k h rs (rotateLink e a t U))
      (windingPairResponse j p b k h (rs++[(e,a)]) U) 0 := by
  change HasDerivAt (fun t : ℝ => realResponse (fun V => windingPairTerm j V p b k h) rs (rotateLink e a t U))
    (realResponse (fun V => windingPairTerm j V p b k h) (rs++[(e,a)]) U) 0
  simp_rw [windingPairTerm_eq_poly]
  exact hasDerivAt_realResponse_polyValue _ _ _ _ _ _


def windingResponseMass {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (b : Bool)
    (k h : Fin 4 → ℤ) (r : ℕ)
    (frames : (Fin r → Link 4 n) → Fin r → WilsonKernelOutputResponse.Frame) : ℝ :=
  ∑ es : Fin r → ↥(windingPairEdges p k h),
    ‖windingPairResponse j p b k h (List.ofFn (fun i =>
      ((es i).1,frames (fun u => (es u).1) i)))‖

lemma windingResponseMass_nonneg {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (b : Bool)
    (k h : Fin 4 → ℤ) (r : ℕ)
    (frames : (Fin r → Link 4 n) → Fin r → WilsonKernelOutputResponse.Frame) :
    0≤windingResponseMass j p b k h r frames := Finset.sum_nonneg (fun _ _ => norm_nonneg _)

lemma windingResponseMass_le {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (b : Bool)
    (k h : Fin 4 → ℤ) (r : ℕ)
    (frames : (Fin r → Link 4 n) → Fin r → WilsonKernelOutputResponse.Frame) :
    windingResponseMass j p b k h r frames≤
      8*‖factorCoefficient j p.2.1.1 p.2.1.2 k‖*‖factorCoefficient j p.2.1.1 p.2.1.2 h‖*
        (windingPairCost k h:ℝ)^(2*r) := by
  let C : ℝ := 8*‖factorCoefficient j p.2.1.1 p.2.1.2 k‖*‖factorCoefficient j p.2.1.1 p.2.1.2 h‖
  let M : ℝ := windingPairCost k h
  have hc : ((windingPairEdges p k h).card:ℝ)≤M := by dsimp [M,windingPairCost];exact_mod_cast card_windingPairEdges_le p k h
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg (windingPairEdges p k h).card : (0:ℝ)≤(windingPairEdges p k h).card) hc r
  calc
    _ ≤ ∑ es : Fin r → ↥(windingPairEdges p k h), C*M^r := by
      apply Finset.sum_le_sum
      intro es _
      simpa only [List.length_ofFn] using norm_windingPairResponse_le j p b k h
        (List.ofFn (fun i => ((es i).1,frames (fun u => (es u).1) i)))
    _ = ((windingPairEdges p k h).card:ℝ)^r*(C*M^r) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
        Fintype.card_coe,nsmul_eq_mul,Nat.cast_pow]
    _ ≤ M^r*(C*M^r) := mul_le_mul_of_nonneg_right hp (by dsimp [C,M];positivity)
    _ = _ := by rw [show 2*r=r+r by omega,pow_add];ring

lemma windingResponseMass_zero_of_length {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (b : Bool)
    (k h : Fin 4 → ℤ) (r : ℕ)
    (frames : (Fin r → Link 4 n) → Fin r → WilsonKernelOutputResponse.Frame) (hh : 2*length h<n+3) :
    windingResponseMass j p b k h r frames=0 := by
  unfold windingResponseMass
  simp only [windingPairResponse_zero_of_length j p b k h _ hh,norm_zero,Finset.sum_const_zero]

/-- Uniform rooted spatial norm of every ordered response, with all support words counted. -/
theorem windingPair_rooted_responses {n : ℕ} (j : ℕ) (e : Link 4 n) (r : ℕ)
    {ε : ℝ} (hε0 : 0≤ε) (hε : ε≤factorDecayRate/1024)
    (frames : Plaquette 4 n → Bool → (Fin 4 → ℤ) → (Fin 4 → ℤ) →
      (Fin r → Link 4 n) → Fin r → WilsonKernelOutputResponse.Frame) :
    (∑pl : Plane 4,∑b : Bool,∑'q : (Fin 4 → ℤ)×(Fin 4 → ℤ),∑x : Site 4 n,
      if e∈windingPairEdges (x,pl) q.1 q.2 then
        Real.exp (2*ε*((windingPairEdges (x,pl) q.1 q.2).card+
          Mettapedia.Combinatorics.PolymerGas.treeLength (windingPairEdges (x,pl) q.1 q.2)))*
            windingResponseMass j (x,pl) b q.1 q.2 r (frames (x,pl) b q.1 q.2) else 0)≤
      windingSupportBudget (2*r)*Real.exp (-factorDecayRate*(n+3:ℝ)/32) := by
  apply windingPair_rooted_majorant j e (2*r) hε0 hε
  · intro pl b q x
    exact windingResponseMass_nonneg _ _ _ _ _ _ _
  · intro pl b q x
    exact windingResponseMass_le _ _ _ _ _ _ _
  · intro pl b q hq x
    exact windingResponseMass_zero_of_length _ _ _ _ _ _ _ hq


lemma summable_windingPairResponse_norm {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (b : Bool)
    (rs : List (Link 4 n × WilsonKernelOutputResponse.Frame)) :
    Summable (fun q : (Fin 4 → ℤ)×(Fin 4 → ℤ) => ‖windingPairResponse j p b q.1 q.2 rs‖) := by
  let a (k : Fin 4 → ℤ) : ℝ := Real.exp ((factorDecayRate/8)*(length k:ℝ))*‖factorCoefficient j p.2.1.1 p.2.1.2 k‖
  have ha : Summable a := summable_factorCoefficient_weighted j p.2.1.1 p.2.1.2
  have ha0 (k : Fin 4 → ℤ) : 0≤a k := by dsimp [a];positivity
  let C : ℝ := 8*integerResponseOrder rs.length*Real.exp (3*factorDecayRate/16)
  apply Summable.of_nonneg_of_le (f:=fun q => C*(a q.1*a q.2)) (fun _ => norm_nonneg _)
  · intro q
    apply (norm_windingPairResponse_le j p b q.1 q.2 rs).trans
    have hx := windingPairCost_weighted_tail q.1 q.2 rs.length 0 (ε:=0)
      (by positivity [factorDecayRate_pos]) (Nat.zero_le _)
    simp only [mul_zero,zero_mul,Nat.cast_zero,Real.exp_zero,mul_one,one_mul] at hx
    have hh := mul_le_mul_of_nonneg_left hx
      (show 0≤8*‖factorCoefficient j p.2.1.1 p.2.1.2 q.1‖*‖factorCoefficient j p.2.1.1 p.2.1.2 q.2‖ by positivity)
    exact hh.trans_eq (by dsimp [C,a];ring)
  · exact (ha.mul_of_nonneg ha ha0 ha0).mul_left C

lemma summable_windingPairResponse {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (b : Bool)
    (rs : List (Link 4 n × WilsonKernelOutputResponse.Frame)) :
    Summable (fun q : (Fin 4 → ℤ)×(Fin 4 → ℤ) => windingPairResponse j p b q.1 q.2 rs) :=
  (summable_windingPairResponse_norm j p b rs).of_norm

lemma summable_windingPairResponse_apply {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (b : Bool)
    (rs : List (Link 4 n × WilsonKernelOutputResponse.Frame)) (U : Field n) :
    Summable (fun q : (Fin 4 → ℤ)×(Fin 4 → ℤ) => windingPairResponse j p b q.1 q.2 rs U) :=
  Summable.of_norm_bounded (summable_windingPairResponse_norm j p b rs)
    (fun q => (windingPairResponse j p b q.1 q.2 rs).norm_coe_le_norm U)

lemma hasDerivAt_tsum_windingPairResponse {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (b : Bool)
    (rs : List (Link 4 n × WilsonKernelOutputResponse.Frame))
    (e : Link 4 n) (a : WilsonKernelOutputResponse.Frame) (U : Field n) :
    HasDerivAt (fun t : ℝ => ∑'q : (Fin 4 → ℤ)×(Fin 4 → ℤ),
      windingPairResponse j p b q.1 q.2 rs (rotateLink e a t U))
      (∑'q : (Fin 4 → ℤ)×(Fin 4 → ℤ),windingPairResponse j p b q.1 q.2 (rs++[(e,a)]) U) 0 := by
  have hh := hasDerivAt_tsum (summable_windingPairResponse_norm j p b (rs++[(e,a)]))
    (fun q t => derivative_at_rotateLink e a _ _ (hasDerivAt_windingPairResponse j p b q.1 q.2 rs e a) U t)
    (fun q t => (windingPairResponse j p b q.1 q.2 (rs++[(e,a)])).norm_coe_le_norm (rotateLink e a t U))
    (show Summable (fun q : (Fin 4 → ℤ)×(Fin 4 → ℤ) => windingPairResponse j p b q.1 q.2 rs (rotateLink e a 0 U)) from
      summable_windingPairResponse_apply j p b rs _) 0
  simpa only [rotateLink_zero] using hh

lemma realResponse_singleton {ι : Type*} [DecidableEq ι] (f : (ι → SU2) → ℝ) (e : ι)
    (a : WilsonKernelOutputResponse.Frame) (U : ι → SU2) :
    realResponse f [(e,a)] U=deriv (fun t : ℝ => f (rotateLink e a t U)) 0 := rfl

theorem realResponse_tsum_windingPair {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (b : Bool)
    (rs : List (Link 4 n × WilsonKernelOutputResponse.Frame)) :
    realResponse (fun U => ∑'q : (Fin 4 → ℤ)×(Fin 4 → ℤ),windingPairTerm j U p b q.1 q.2) rs=
      fun U => ∑'q : (Fin 4 → ℤ)×(Fin 4 → ℤ),windingPairResponse j p b q.1 q.2 rs U := by
  induction rs using List.reverseRecOn with
  | nil => rfl
  | append_singleton rs r ih =>
    rcases r with ⟨e,a⟩
    rw [realResponse_append,ih]
    funext U
    exact (hasDerivAt_tsum_windingPairResponse j p b rs e a U).deriv


lemma windingPairResponse_depends {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (b : Bool)
    (k h : Fin 4 → ℤ) (rs : List (Link 4 n × WilsonKernelOutputResponse.Frame)) (U V : Field n)
    (hUV : ∀e∈windingPairEdges p k h,U e=V e) :
    windingPairResponse j p b k h rs U=windingPairResponse j p b k h rs V :=
  realResponse_depends _ _ (fun U V => windingPairTerm_depends j U V p b k h) rs U V hUV

lemma windingPairResponse_zero_of_outside {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (b : Bool)
    (k h : Fin 4 → ℤ) (rs : List (Link 4 n × WilsonKernelOutputResponse.Frame))
    (hout : ∃r∈rs,r.1∉windingPairEdges p k h) : windingPairResponse j p b k h rs=0 := by
  ext U
  exact congrFun (realResponse_zero_of_outside _ _
    (fun U V => windingPairTerm_depends j U V p b k h) rs hout) U

/-- Uniform summability justifies differentiating the full signed reconstruction. -/
theorem kineticHolonomyTerm_ordered_response {n : ℕ} (j : ℕ) (p : Plaquette 4 n)
    (rs : List (Link 4 n × WilsonKernelOutputResponse.Frame)) :
    realResponse (fun U => kineticHolonomyTerm j U p) rs=
      fun U => (∑'q : (Fin 4 → ℤ)×(Fin 4 → ℤ),windingPairResponse j p false q.1 q.2 rs U)+
        ∑'q : (Fin 4 → ℤ)×(Fin 4 → ℤ),windingPairResponse j p true q.1 q.2 rs U := by
  induction rs using List.reverseRecOn with
  | nil =>
    funext U
    exact kineticHolonomyTerm_eq_pairSum j U p
  | append_singleton rs r ih =>
    rcases r with ⟨e,a⟩
    rw [realResponse_append,ih]
    funext U
    exact ((hasDerivAt_tsum_windingPairResponse j p false rs e a U).fun_add
      (hasDerivAt_tsum_windingPairResponse j p true rs e a U)).deriv


end Mettapedia.QuantumTheory.YangMills.WilsonKineticWinding
