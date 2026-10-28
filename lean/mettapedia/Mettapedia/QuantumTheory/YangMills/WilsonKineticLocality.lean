import Mettapedia.QuantumTheory.YangMills.WilsonKineticResponse

/-!
# Ordered supports and translation incidence of the Wilson kinetic reference

Reference connectors use paths rather than entire surrounding balls.
Counting translated path supports charges their length once. This
preserves the polynomial cost needed for local response row estimates.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
open scoped Classical Quaternion
namespace Mettapedia.QuantumTheory.YangMills.WilsonKineticLocality
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedBlock
open SU2WilsonAveragedPaths WilsonKineticReference WilsonKineticResponse

/-- Translation of an oriented positive link. -/
def translateLink {n : ℕ} (a : Site 4 n) (e : Link 4 n) : Link 4 n := (a+e.1,e.2)

def walkEdges {n : ℕ} (x : Site 4 n) : List (Fin 4) → Finset (Link 4 n)
  | [] => ∅
  | μ::ds => insert (x,μ) (walkEdges (x+step μ) ds)

lemma card_walkEdges_le {n : ℕ} (x : Site 4 n) (ds : List (Fin 4)) :
    (walkEdges x ds).card ≤ ds.length := by
  induction ds generalizing x with
  | nil => simp [walkEdges]
  | cons μ ds ih =>
    exact (card_insert_le _ _).trans (by simpa only [List.length_cons,add_comm] using Nat.add_le_add_right (ih (x+step μ)) 1)

lemma walk_depends {n : ℕ} {E : Type*} [Group E] (U W : Link 4 n → E)
    (x : Site 4 n) (ds : List (Fin 4)) (h : ∀ e ∈ walkEdges x ds,U e=W e) :
    walk U x ds=walk W x ds := by
  induction ds generalizing x with
  | nil => rfl
  | cons μ ds ih =>
    simp only [walk]
    rw [h (x,μ) (mem_insert_self _ _),ih (x+step μ) (fun e he => h e (mem_insert_of_mem he))]

lemma walkEdges_translate {n : ℕ} (a x : Site 4 n) (ds : List (Fin 4)) :
    walkEdges (a+x) ds=(walkEdges x ds).image (translateLink a) := by
  induction ds generalizing x with
  | nil => simp [walkEdges]
  | cons μ ds ih =>
    simp only [walkEdges,image_insert,translateLink]
    rw [show a+x+step μ=a+(x+step μ) by abel,ih]

def axisEdges {n : ℕ} (x : Site 4 n) (μ : Fin 4) (z : ℤ) : Finset (Link 4 n) :=
  walkEdges (if z<0 then x+z • step μ else x) (List.replicate z.natAbs μ)

lemma card_axisEdges_le {n : ℕ} (x : Site 4 n) (μ : Fin 4) (z : ℤ) :
    (axisEdges x μ z).card ≤ z.natAbs := by
  simpa only [axisEdges,List.length_replicate] using
    card_walkEdges_le (if z<0 then x+z • step μ else x) (List.replicate z.natAbs μ)

lemma axis_depends {n : ℕ} {E : Type*} [Group E] (U W : Link 4 n → E)
    (x : Site 4 n) (μ : Fin 4) (z : ℤ) (h : ∀ e ∈ axisEdges x μ z,U e=W e) :
    axisTransport U x μ z=axisTransport W x μ z := by
  unfold axisTransport
  split_ifs with hz
  · exact congrArg Inv.inv (walk_depends U W _ _ (by simpa only [axisEdges,hz,ite_true] using h))
  · exact walk_depends U W _ _ (by simpa only [axisEdges,hz,ite_false] using h)

lemma axisEdges_translate {n : ℕ} (a x : Site 4 n) (μ : Fin 4) (z : ℤ) :
    axisEdges (a+x) μ z=(axisEdges x μ z).image (translateLink a) := by
  unfold axisEdges
  split_ifs
  · rw [show a+x+z • step μ=a+(x+z • step μ) by abel,walkEdges_translate]
  · exact walkEdges_translate a x _

lemma coordinatePoint_translate {n : ℕ} (a x y : Site 4 n) (μ : ℕ) :
    coordinatePoint (a+x) (a+y) μ=a+coordinatePoint x y μ := by
  funext ν
  simp only [coordinatePoint,Pi.add_apply]
  split_ifs <;> rfl

lemma connectorLength_translate {n : ℕ} (a x y : Site 4 n) :
    connectorLength (a+x) (a+y)=connectorLength x y := by
  simp only [connectorLength,Pi.add_apply,add_sub_add_left_eq_sub]

def connectorEdges {n : ℕ} (x y : Site 4 n) : Finset (Link 4 n) :=
  axisEdges (coordinatePoint x y 0) 0 (y 0-x 0).valMinAbs ∪
  axisEdges (coordinatePoint x y 1) 1 (y 1-x 1).valMinAbs ∪
  axisEdges (coordinatePoint x y 2) 2 (y 2-x 2).valMinAbs ∪
  axisEdges (coordinatePoint x y 3) 3 (y 3-x 3).valMinAbs

lemma card_connectorEdges_le {n : ℕ} (x y : Site 4 n) :
    (connectorEdges x y).card ≤ connectorLength x y := by
  have h0 := card_axisEdges_le (coordinatePoint x y 0) 0 (y 0-x 0).valMinAbs
  have h1 := card_axisEdges_le (coordinatePoint x y 1) 1 (y 1-x 1).valMinAbs
  have h2 := card_axisEdges_le (coordinatePoint x y 2) 2 (y 2-x 2).valMinAbs
  have h3 := card_axisEdges_le (coordinatePoint x y 3) 3 (y 3-x 3).valMinAbs
  unfold connectorEdges
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add h0 h1)) h2)) h3).trans_eq
  simp only [connectorLength,Fin.sum_univ_four]

lemma connector_depends {n : ℕ} {E : Type*} [Group E] (U W : Link 4 n → E)
    (x y : Site 4 n) (h : ∀ e ∈ connectorEdges x y,U e=W e) :
    WilsonKineticReference.connector U x y=WilsonKineticReference.connector W x y := by
  have hh (μ : Fin 4) :
      axisTransport U (coordinatePoint x y μ.val) μ (y μ-x μ).valMinAbs=
      axisTransport W (coordinatePoint x y μ.val) μ (y μ-x μ).valMinAbs := by
    apply axis_depends
    intro e he
    apply h e
    fin_cases μ <;> simp only [connectorEdges,mem_union] <;> tauto
  unfold WilsonKineticReference.connector
  exact congrArg₂ (·*·) (congrArg₂ (·*·) (congrArg₂ (·*·) (hh 0) (hh 1)) (hh 2)) (hh 3)

lemma connectorEdges_translate {n : ℕ} (a x y : Site 4 n) :
    connectorEdges (a+x) (a+y)=(connectorEdges x y).image (translateLink a) := by
  simp only [connectorEdges,Pi.add_apply,add_sub_add_left_eq_sub,coordinatePoint_translate,
    axisEdges_translate,image_union]

def basedEdges {n : ℕ} (x : Site 4 n) (p : Plaquette 4 n) : Finset (Link 4 n) :=
  connectorEdges x p.1 ∪ support p

lemma card_basedEdges_le {n : ℕ} (x : Site 4 n) (p : Plaquette 4 n) :
    (basedEdges x p).card ≤ connectorLength x p.1+4 :=
  (card_union_le _ _).trans (Nat.add_le_add (card_connectorEdges_le x p.1) (card_support_le p))

lemma basedPlaquette_depends {n : ℕ} (U W : Field n) (x : Site 4 n) (p : Plaquette 4 n)
    (h : ∀ e ∈ basedEdges x p,U e=W e) : basedPlaquette U x p=basedPlaquette W x p := by
  have hc := connector_depends U W x p.1 (fun e he => h e (mem_union_left _ he))
  have hp : holonomy (fun i => U (linkAt p i))=holonomy (fun i => W (linkAt p i)) := by
    apply congrArg holonomy
    funext i
    exact h (linkAt p i) (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
  simp only [basedPlaquette,hc,hp]

def pairEdges {n : ℕ} (p : Plaquette 4 n) (y z : Site 4 n) : Finset (Link 4 n) :=
  basedEdges p.1 (y,p.2) ∪ basedEdges p.1 (z,p.2)

lemma card_pairEdges_le {n : ℕ} (p : Plaquette 4 n) (y z : Site 4 n) :
    (pairEdges p y z).card ≤ 2*connectorLength p.1 y+4+(2*connectorLength p.1 z+4) := by
  have hh := (card_union_le (basedEdges p.1 (y,p.2)) (basedEdges p.1 (z,p.2))).trans
    (Nat.add_le_add (card_basedEdges_le p.1 (y,p.2)) (card_basedEdges_le p.1 (z,p.2)))
  change (pairEdges p y z).card ≤ (connectorLength p.1 y+4)+(connectorLength p.1 z+4) at hh
  exact hh.trans (by omega)

lemma pairTerm_depends {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (y z : Site 4 n) (U W : Field n)
    (h : ∀ e ∈ pairEdges p y z,U e=W e) : pairTerm j p y z U=pairTerm j p y z W := by
  have hy := basedPlaquette_depends U W p.1 (y,p.2) (fun e he => h e (mem_union_left _ he))
  have hz := basedPlaquette_depends U W p.1 (z,p.2) (fun e he => h e (mem_union_right _ he))
  simp only [pairTerm,hy,hz]

lemma linkAt_translate {n : ℕ} (a : Site 4 n) (p : Plaquette 4 n) (i : Fin 4) :
    linkAt (a+p.1,p.2) i=translateLink a (linkAt p i) := by
  fin_cases i <;> simp [linkAt,translateLink,add_assoc]

lemma support_translate {n : ℕ} (a : Site 4 n) (p : Plaquette 4 n) :
    support (a+p.1,p.2)=(support p).image (translateLink a) := by
  simp only [support,image_image,Function.comp_def,←linkAt_translate]

lemma basedEdges_translate {n : ℕ} (a x : Site 4 n) (p : Plaquette 4 n) :
    basedEdges (a+x) (a+p.1,p.2)=(basedEdges x p).image (translateLink a) := by
  simp only [basedEdges,connectorEdges_translate,support_translate,image_union]

lemma pairEdges_translate {n : ℕ} (a : Site 4 n) (p : Plaquette 4 n) (y z : Site 4 n) :
    pairEdges (a+p.1,p.2) (a+y) (a+z)=(pairEdges p y z).image (translateLink a) := by
  simp only [pairEdges,image_union]
  rw [basedEdges_translate a p.1 (y,p.2),basedEdges_translate a p.1 (z,p.2)]

/-- A translated finite path charges a fixed link at most once per path link. -/
theorem sum_translation_incidence_le {n : ℕ} (S : Finset (Link 4 n)) (e : Link 4 n) :
    (∑ a : Site 4 n,if e∈S.image (translateLink a) then (1:ℝ) else 0) ≤ (S.card:ℝ) := by
  have hfirst (a : Site 4 n) : (if e∈S.image (translateLink a) then (1:ℝ) else 0) ≤
      ∑ q ∈ S,if translateLink a q=e then (1:ℝ) else 0 := by
    split_ifs with he
    · obtain ⟨q,hq,heq⟩ := mem_image.mp he
      have hh := Finset.single_le_sum (s := S)
        (f := fun q => if translateLink a q=e then (1:ℝ) else 0)
        (fun q _ => ite_nonneg zero_le_one le_rfl) hq
      simpa only [heq,ite_true] using hh
    · exact Finset.sum_nonneg (fun _ _ => ite_nonneg zero_le_one le_rfl)
  apply (Finset.sum_le_sum (fun a _ => hfirst a)).trans
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _q ∈ S,(1:ℝ) := by
      apply Finset.sum_le_sum
      intro q _
      by_cases hd : q.2=e.2
      · have he (a : Site 4 n) : translateLink a q=e ↔ a=e.1-q.1 := by
          constructor
          · intro h
            exact eq_sub_iff_add_eq.mpr (congrArg Prod.fst h)
          · intro h
            apply Prod.ext
            · exact eq_sub_iff_add_eq.mp h
            · exact hd
        simp only [he,Finset.sum_ite_eq',mem_univ,ite_true]
        exact le_rfl
      · have he (a : Site 4 n) : translateLink a q≠e := by
          intro h
          have hh := congrArg (fun v : Link 4 n => v.2) h
          exact hd hh
        simp only [he,ite_false,sum_const_zero]
        norm_num
    _ = _ := by simp

lemma factorKernel_translate (n j : ℕ) (μ ν : Fin 4) (a x y : Site 4 n) :
    factorKernel n j μ ν (a+x) (a+y)=factorKernel n j μ ν x y := by
  simp only [factorKernel,Pi.add_apply,add_sub_add_left_eq_sub]

lemma pairJetMajorant_translate {n : ℕ} (j : ℕ) (a : Site 4 n) (p : Plaquette 4 n)
    (y z : Site 4 n) (k : ℕ) :
    pairJetMajorant j (a+p.1,p.2) (a+y) (a+z) k=pairJetMajorant j p y z k := by
  simp only [pairJetMajorant,factorKernel_translate,connectorLength_translate]

lemma pairJetMajorant_mul_card_le {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (y z : Site 4 n) (k : ℕ) :
    pairJetMajorant j p y z k*((pairEdges p y z).card:ℝ) ≤ pairJetMajorant j p y z (k+1) := by
  have hc : ((pairEdges p y z).card:ℝ) ≤
      2*(connectorLength p.1 y:ℝ)+4+(2*(connectorLength p.1 z:ℝ)+4) := by
    exact_mod_cast card_pairEdges_le p y z
  unfold pairJetMajorant
  rw [pow_succ]
  exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (by ring)

/-- Translation incidence for a nonnegative coefficient majorant. -/
theorem plane_incidence_of_translation (n : ℕ) (pl : Plane 4) (e : Link 4 n)
    (M : Site 4 n → Site 4 n → Site 4 n → ℝ) (B : Site 4 n → Site 4 n → ℝ)
    (hM : ∀ a b,0 ≤ M 0 a b)
    (htranslate : ∀ x a b,M x (x+a) (x+b)=M 0 a b)
    (hcard : ∀ a b,M 0 a b*((pairEdges (0,pl) a b).card:ℝ) ≤ B a b) :
    (∑ x : Site 4 n,∑ y : Site 4 n,∑ z : Site 4 n,
      if e∈pairEdges (x,pl) y z then M x y z else 0) ≤
      ∑ a : Site 4 n,∑ b : Site 4 n,B a b := by
  let f := fun x y z : Site 4 n => if e∈pairEdges (x,pl) y z then M x y z else 0
  have hreindex (x : Site 4 n) : (∑ y : Site 4 n,∑ z : Site 4 n,f x y z)=
      ∑ a : Site 4 n,∑ b : Site 4 n,f x (x+a) (x+b) := by
    symm
    calc
      _ = ∑ a : Site 4 n,∑ z : Site 4 n,f x (x+a) z := by
        apply Finset.sum_congr rfl
        intro a _
        exact Equiv.sum_comp (Equiv.addLeft x) (fun z => f x (x+a) z)
      _ = _ := Equiv.sum_comp (Equiv.addLeft x) (fun y => ∑ z : Site 4 n,f x y z)
  have hrow (a b : Site 4 n) : (∑ x : Site 4 n,f x (x+a) (x+b)) ≤ B a b := by
    let S := pairEdges (0,pl) a b
    have he (x : Site 4 n) : f x (x+a) (x+b)=
        (if e∈S.image (translateLink x) then (1:ℝ) else 0)*M 0 a b := by
      have hS := pairEdges_translate x (0,pl) a b
      simp only [add_zero] at hS
      dsimp only [f]
      rw [hS,htranslate]
      change (if e∈S.image (translateLink x) then M 0 a b else 0)=_
      split_ifs <;> simp
    simp_rw [he]
    rw [←Finset.sum_mul]
    apply (mul_le_mul_of_nonneg_right (sum_translation_incidence_le S e) (hM a b)).trans
    simpa only [S,mul_comm] using hcard a b
  change (∑ x : Site 4 n,∑ y : Site 4 n,∑ z : Site 4 n,f x y z) ≤ _
  calc
    _ = ∑ x : Site 4 n,∑ a : Site 4 n,∑ b : Site 4 n,f x (x+a) (x+b) :=
      Finset.sum_congr rfl (fun x _ => hreindex x)
    _ = ∑ a : Site 4 n,∑ b : Site 4 n,∑ x : Site 4 n,f x (x+a) (x+b) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => hrow a b))

/-- Path incidence spends one extra connector moment, without a volume factor. -/
theorem plane_pair_incidence_le (n j : ℕ) (pl : Plane 4) (e : Link 4 n) (k : ℕ) :
    (∑ x : Site 4 n,∑ y : Site 4 n,∑ z : Site 4 n,
      if e∈pairEdges (x,pl) y z then pairJetMajorant j (x,pl) y z k else 0) ≤
        pairResponseBudget (k+1) := by
  apply (plane_incidence_of_translation n pl e
    (fun x y z => pairJetMajorant j (x,pl) y z k)
    (fun a b => pairJetMajorant j (0,pl) a b (k+1))
    (fun a b => pairJetMajorant_nonneg _ _ _ _ _)
    (fun x a b => by simpa only [add_zero] using pairJetMajorant_translate j x (0,pl) a b k)
    (fun a b => pairJetMajorant_mul_card_le j (0,pl) a b k)).trans
  apply le_trans _ (weighted_pair_majorant n j (0,pl) (k+1))
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  exact le_mul_of_one_le_left (pairJetMajorant_nonneg _ _ _ _ _)
    (Real.one_le_exp (mul_nonneg responseRate_pos.le (add_nonneg dist_nonneg dist_nonneg)))

/-- The full supported reference row has a fixed six-plane incidence budget. -/
theorem pair_incidence_le (n j : ℕ) (e : Link 4 n) (k : ℕ) :
    (∑ p : Plaquette 4 n,∑ y : Site 4 n,∑ z : Site 4 n,
      if e∈pairEdges p y z then pairJetMajorant j p y z k else 0) ≤
        6*pairResponseBudget (k+1) := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  calc
    _ ≤ ∑ _pl : Plane 4,pairResponseBudget (k+1) :=
      Finset.sum_le_sum (fun pl _ => plane_pair_incidence_le n j pl e k)
    _ = _ := by
      have hc : Fintype.card (Plane 4)=6 := by decide
      simp only [sum_const,card_univ,hc,nsmul_eq_mul,Nat.cast_ofNat]

lemma position_translate {n : ℕ} (a : Site 4 n) (e : Link 4 n) :
    position (translateLink a e)=position (a,(0:Fin 4))+position e := by
  funext μ
  exact map_add (coordinateCircle n) (a μ) (e.1 μ)

lemma dist_translateLink {n : ℕ} (a : Site 4 n) (e f : Link 4 n) :
    dist (translateLink a e) (translateLink a f)=dist e f := by
  simp only [dist_link_eq,position_translate,dist_add_left]

lemma position_step_norm_le {n : ℕ} (μ : Fin 4) : ‖position ((step μ : Site 4 n),(0:Fin 4))‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro ν
  by_cases h : ν=μ
  · simpa only [position,step,h,Pi.single_eq_same,ite_true] using norm_coordinateCircle_one_le n
  · simp [position,step,h]

lemma dist_zstep_le {n : ℕ} (x : Site 4 n) (μ : Fin 4) (z : ℤ) :
    dist ((x+z • step μ),(0:Fin 4)) (x,(0:Fin 4)) ≤ (z.natAbs:ℝ) := by
  have he : position ((x+z • step μ),(0:Fin 4))=
      position (x,(0:Fin 4))+z • position ((step μ : Site 4 n),(0:Fin 4)) := by
    funext ν
    simp only [position,Pi.add_apply,Pi.smul_apply,map_add,map_zsmul]
  have hn : ‖z‖=(z.natAbs:ℝ) := by
    change |(z:ℝ)|=(z.natAbs:ℝ)
    have hh := congrArg (fun v : ℤ => (v:ℝ)) (Int.natCast_natAbs z)
    rw [Int.cast_natCast,Int.cast_abs] at hh
    exact hh.symm
  rw [dist_link_eq,he]
  calc
    _ = ‖z • position ((step μ : Site 4 n),(0:Fin 4))‖ := by simp [dist_eq_norm]
    _ ≤ ‖z‖*‖position ((step μ : Site 4 n),(0:Fin 4))‖ := norm_zsmul_le _ _
    _ ≤ ‖z‖*1 := mul_le_mul_of_nonneg_left (position_step_norm_le μ) (norm_nonneg _)
    _ = _ := by rw [hn,mul_one]

lemma walkEdges_distance_le {n : ℕ} (x : Site 4 n) (ds : List (Fin 4))
    (e : Link 4 n) (he : e∈walkEdges x ds) : dist e (x,(0:Fin 4)) ≤ (ds.length:ℝ) := by
  induction ds generalizing x with
  | nil => simp [walkEdges] at he
  | cons μ ds ih =>
    simp only [walkEdges,mem_insert] at he
    rcases he with rfl|he
    · have hd : dist ((x,μ) : Link 4 n) (x,(0:Fin 4))=0 := by
        rw [dist_link_eq_zero_iff]
      rw [hd]
      positivity
    · have hstep : dist (x+step μ,(0:Fin 4)) (x,(0:Fin 4)) ≤ 1 := by
        simpa only [one_smul,Int.natAbs_one,Nat.cast_one] using dist_zstep_le x μ 1
      have hh := dist_triangle e (x+step μ,(0:Fin 4)) (x,(0:Fin 4))
      have hi := ih (x+step μ) he
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith only [hh,hi,hstep]

lemma axisEdges_distance_le {n : ℕ} (x : Site 4 n) (μ : Fin 4) (z : ℤ)
    (e : Link 4 n) (he : e∈axisEdges x μ z) : dist e (x,(0:Fin 4)) ≤ 2*(z.natAbs:ℝ) := by
  unfold axisEdges at he
  split_ifs at he with hz
  · have hh := walkEdges_distance_le (x+z • step μ) (List.replicate z.natAbs μ) e he
    simp only [List.length_replicate] at hh
    have ht := dist_triangle e (x+z • step μ,(0:Fin 4)) (x,(0:Fin 4))
    have hd := dist_zstep_le x μ z
    linarith only [hh,ht,hd]
  · have hh := walkEdges_distance_le x (List.replicate z.natAbs μ) e he
    simp only [List.length_replicate] at hh
    have hn : (0:ℝ) ≤ (z.natAbs:ℝ) := Nat.cast_nonneg _
    linarith only [hh,hn]

lemma coordinatePoint_distance_le {n : ℕ} (x y : Site 4 n) (μ : ℕ) :
    dist (coordinatePoint x y μ,(0:Fin 4)) (x,(0:Fin 4)) ≤ (connectorLength x y:ℝ) := by
  rw [dist_link_eq]
  apply (dist_pi_le_iff (Nat.cast_nonneg (connectorLength x y))).mpr
  intro ν
  have hs : ((y ν-x ν).valMinAbs.natAbs:ℝ) ≤ (connectorLength x y:ℝ) := by
    exact_mod_cast Finset.single_le_sum (s := univ)
      (f := fun ι : Fin 4 => (y ι-x ι).valMinAbs.natAbs) (fun _ _ => Nat.zero_le _) (mem_univ ν)
  by_cases h : ν.val<μ
  · change dist (coordinateCircle n ((coordinatePoint x y μ) ν)) (coordinateCircle n (x ν)) ≤ _
    simp only [coordinatePoint,h,ite_true]
    have hd := coordinate_distance n x y ν
    rw [dist_comm]
    exact (le_of_eq hd).trans hs
  · change dist (coordinateCircle n ((coordinatePoint x y μ) ν)) (coordinateCircle n (x ν)) ≤ _
    simp only [coordinatePoint,h,ite_false,dist_self]
    positivity

lemma connectorEdges_distance_le {n : ℕ} (x y : Site 4 n) (e : Link 4 n)
    (he : e∈connectorEdges x y) : dist e (x,(0:Fin 4)) ≤ 3*(connectorLength x y:ℝ) := by
  have hh (μ : Fin 4) (hμ : e∈axisEdges (coordinatePoint x y μ.val) μ (y μ-x μ).valMinAbs) :
      dist e (x,(0:Fin 4)) ≤ 3*(connectorLength x y:ℝ) := by
    have h1 := axisEdges_distance_le (coordinatePoint x y μ.val) μ (y μ-x μ).valMinAbs e hμ
    have h2 := coordinatePoint_distance_le x y μ.val
    have h3 : ((y μ-x μ).valMinAbs.natAbs:ℝ) ≤ (connectorLength x y:ℝ) := by
      exact_mod_cast Finset.single_le_sum (s := univ)
        (f := fun ι : Fin 4 => (y ι-x ι).valMinAbs.natAbs) (fun _ _ => Nat.zero_le _) (mem_univ μ)
    have ht := dist_triangle e (coordinatePoint x y μ.val,(0:Fin 4)) (x,(0:Fin 4))
    linarith only [h1,h2,h3,ht]
  simp only [connectorEdges,mem_union] at he
  rcases he with ((he|he)|he)|he
  · exact hh 0 he
  · exact hh 1 he
  · exact hh 2 he
  · exact hh 3 he

lemma support_distance_le_one {n : ℕ} (p : Plaquette 4 n) (e : Link 4 n)
    (he : e∈support p) : dist e (p.1,(0:Fin 4)) ≤ 1 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  rw [dist_link_eq]
  apply (dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro μ
  exact dist_coordinateCircle_le_one (linkAt_coordinate p i μ) (Or.inl rfl)

lemma basedEdges_distance_le {n : ℕ} (x : Site 4 n) (p : Plaquette 4 n) (e : Link 4 n)
    (he : e∈basedEdges x p) : dist e (x,(0:Fin 4)) ≤ 3*(connectorLength x p.1:ℝ)+1 := by
  rcases mem_union.mp he with he|he
  · have hh := connectorEdges_distance_le x p.1 e he
    linarith only [hh]
  · have h1 := support_distance_le_one p e he
    have h2 := coordinatePoint_distance_le x p.1 4
    simp only [coordinatePoint_four] at h2
    have h3 : (0:ℝ) ≤ (connectorLength x p.1:ℝ) := Nat.cast_nonneg _
    have ht := dist_triangle e (p.1,(0:Fin 4)) (x,(0:Fin 4))
    linarith only [h1,h2,h3,ht]

lemma pairEdges_distance_le {n : ℕ} (p : Plaquette 4 n) (y z : Site 4 n) (e : Link 4 n)
    (he : e∈pairEdges p y z) :
    dist e (p.1,(0:Fin 4)) ≤
      2*(2*(connectorLength p.1 y:ℝ)+4+(2*(connectorLength p.1 z:ℝ)+4)) := by
  have hy : (0:ℝ) ≤ (connectorLength p.1 y:ℝ) := Nat.cast_nonneg _
  have hz : (0:ℝ) ≤ (connectorLength p.1 z:ℝ) := Nat.cast_nonneg _
  rcases mem_union.mp he with he|he
  · have hh := basedEdges_distance_le p.1 (y,p.2) e he
    change dist e (p.1,(0:Fin 4)) ≤ 3*(connectorLength p.1 y:ℝ)+1 at hh
    linarith only [hh,hy,hz]
  · have hh := basedEdges_distance_le p.1 (z,p.2) e he
    change dist e (p.1,(0:Fin 4)) ≤ 3*(connectorLength p.1 z:ℝ)+1 at hh
    linarith only [hh,hy,hz]

/-- Exponential length weights for the same ordered pair responses. -/
def lengthWeightedMajorant {n : ℕ} (ε : ℝ) (j : ℕ) (p : Plaquette 4 n)
    (y z : Site 4 n) (k : ℕ) : ℝ :=
  Real.exp (ε*(2*(connectorLength p.1 y:ℝ)+4+(2*(connectorLength p.1 z:ℝ)+4)))*
    pairJetMajorant j p y z k

lemma lengthWeightedMajorant_nonneg {n : ℕ} (ε : ℝ) (j : ℕ) (p : Plaquette 4 n)
    (y z : Site 4 n) (k : ℕ) : 0 ≤ lengthWeightedMajorant ε j p y z k :=
  mul_nonneg (Real.exp_pos _).le (pairJetMajorant_nonneg _ _ _ _ _)

lemma lengthWeightedMajorant_translate {n : ℕ} (ε : ℝ) (j : ℕ) (a : Site 4 n)
    (p : Plaquette 4 n) (y z : Site 4 n) (k : ℕ) :
    lengthWeightedMajorant ε j (a+p.1,p.2) (a+y) (a+z) k=lengthWeightedMajorant ε j p y z k := by
  simp only [lengthWeightedMajorant,connectorLength_translate,pairJetMajorant_translate]

lemma lengthWeightedMajorant_mul_card_le {n : ℕ} (ε : ℝ) (j : ℕ)
    (p : Plaquette 4 n) (y z : Site 4 n) (k : ℕ) :
    lengthWeightedMajorant ε j p y z k*((pairEdges p y z).card:ℝ) ≤
      lengthWeightedMajorant ε j p y z (k+1) := by
  simpa only [lengthWeightedMajorant,mul_assoc] using
    mul_le_mul_of_nonneg_left (pairJetMajorant_mul_card_le j p y z k) (Real.exp_pos _).le

lemma lengthWeightedMajorant_sum_le (n j : ℕ) (p : Plaquette 4 n) (k : ℕ)
    {ε : ℝ} (hε : ε ≤ factorDecayRate/64) :
    (∑ y : Site 4 n,∑ z : Site 4 n,lengthWeightedMajorant ε j p y z k) ≤
      Real.exp (factorDecayRate/8)*pairResponseBudget k := by
  have hp (y z : Site 4 n) : lengthWeightedMajorant ε j p y z k ≤
      Real.exp (factorDecayRate/8)*Real.exp (responseRate*(dist (p.1,(0:Fin 4)) (y,(0:Fin 4))+
        dist (p.1,(0:Fin 4)) (z,(0:Fin 4))))*pairJetMajorant j p y z k := by
    let L : ℝ := 2*(connectorLength p.1 y:ℝ)+4+(2*(connectorLength p.1 z:ℝ)+4)
    have hL : 0 ≤ L := by dsimp [L];positivity
    have hy := connectorLength_le p.1 y
    have hz := connectorLength_le p.1 z
    have hmul := mul_le_mul_of_nonneg_right hε hL
    have hd := add_nonneg (dist_nonneg (x := (p.1,(0:Fin 4))) (y := (y,(0:Fin 4))))
      (dist_nonneg (x := (p.1,(0:Fin 4))) (y := (z,(0:Fin 4))))
    have hlen : L ≤ 8*(dist (p.1,(0:Fin 4)) (y,(0:Fin 4))+
      dist (p.1,(0:Fin 4)) (z,(0:Fin 4)))+8 := by dsimp only [L];linarith only [hy,hz]
    have hm := mul_le_mul_of_nonneg_left hlen (div_nonneg factorDecayRate_pos.le (by norm_num : (0:ℝ) ≤ 64))
    have hpos := mul_nonneg factorDecayRate_pos.le hd
    have hexp : ε*L ≤ factorDecayRate/8+responseRate*(dist (p.1,(0:Fin 4)) (y,(0:Fin 4))+
      dist (p.1,(0:Fin 4)) (z,(0:Fin 4))) := by unfold responseRate; nlinarith only [hm,hmul,hpos]
    unfold lengthWeightedMajorant
    exact mul_le_mul_of_nonneg_right
      ((Real.exp_le_exp.mpr hexp).trans_eq (Real.exp_add _ _)) (pairJetMajorant_nonneg _ _ _ _ _)
  calc
    _ ≤ ∑ y : Site 4 n,∑ z : Site 4 n,
      Real.exp (factorDecayRate/8)*Real.exp (responseRate*(dist (p.1,(0:Fin 4)) (y,(0:Fin 4))+
        dist (p.1,(0:Fin 4)) (z,(0:Fin 4))))*pairJetMajorant j p y z k :=
      Finset.sum_le_sum (fun y _ => Finset.sum_le_sum (fun z _ => hp y z))
    _ = Real.exp (factorDecayRate/8)*(∑ y : Site 4 n,∑ z : Site 4 n,
      Real.exp (responseRate*(dist (p.1,(0:Fin 4)) (y,(0:Fin 4))+
        dist (p.1,(0:Fin 4)) (z,(0:Fin 4))))*pairJetMajorant j p y z k) := by
      simp only [Finset.mul_sum,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (weighted_pair_majorant n j p k) (Real.exp_pos _).le

theorem plane_lengthWeighted_incidence_le (n j : ℕ) (pl : Plane 4) (e : Link 4 n) (k : ℕ)
    {ε : ℝ} (hε : ε ≤ factorDecayRate/64) :
    (∑ x : Site 4 n,∑ y : Site 4 n,∑ z : Site 4 n,
      if e∈pairEdges (x,pl) y z then lengthWeightedMajorant ε j (x,pl) y z k else 0) ≤
        Real.exp (factorDecayRate/8)*pairResponseBudget (k+1) := by
  apply (plane_incidence_of_translation n pl e
    (fun x y z => lengthWeightedMajorant ε j (x,pl) y z k)
    (fun a b => lengthWeightedMajorant ε j (0,pl) a b (k+1))
    (fun a b => lengthWeightedMajorant_nonneg _ _ _ _ _ _)
    (fun x a b => by simpa only [add_zero] using lengthWeightedMajorant_translate ε j x (0,pl) a b k)
    (fun a b => lengthWeightedMajorant_mul_card_le ε j (0,pl) a b k)).trans
    (lengthWeightedMajorant_sum_le n j (0,pl) (k+1) hε)

theorem lengthWeighted_incidence_le (n j : ℕ) (e : Link 4 n) (k : ℕ)
    {ε : ℝ} (hε : ε ≤ factorDecayRate/64) :
    (∑ p : Plaquette 4 n,∑ y : Site 4 n,∑ z : Site 4 n,
      if e∈pairEdges p y z then lengthWeightedMajorant ε j p y z k else 0) ≤
        6*Real.exp (factorDecayRate/8)*pairResponseBudget (k+1) := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  calc
    _ ≤ ∑ _pl : Plane 4,Real.exp (factorDecayRate/8)*pairResponseBudget (k+1) :=
      Finset.sum_le_sum (fun pl _ => plane_lengthWeighted_incidence_le n j pl e k hε)
    _ = _ := by
      have hc : Fintype.card (Plane 4)=6 := by decide
      simp only [sum_const,card_univ,hc,nsmul_eq_mul,Nat.cast_ofNat]
      ring

end Mettapedia.QuantumTheory.YangMills.WilsonKineticLocality
