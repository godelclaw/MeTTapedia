/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.FiniteWitnesses
import Mettapedia.ProbabilityTheory.ReplicaSwitching

/-!
# Weighted connections through active vertices

A joint marked-tail estimate bounds a connection by a sum over simple
paths. A nonnegative supersolution for the exponentially weighted walk
kernel controls that finite sum, with terminal values only on the target.
The two-part specialization allows ordinary edges between physical bad
vertices and activation vertices that connect specified sets of them.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Finset MeasureTheory
open scoped Classical BigOperators

namespace Mettapedia.ProbabilityTheory.FiniteWitnesses

variable {V Y : Type*} [PseudoMetricSpace Y]

/-- Sum of the physical lengths of the steps of a walk. -/
def walkDistance {G : SimpleGraph V} (pos : V → Y) : {x y : V} → G.Walk x y → ℝ
  | _, _, .nil => 0
  | x, _, .cons (v := z) _ p => dist (pos x) (pos z) + walkDistance pos p

theorem dist_le_walkDistance {G : SimpleGraph V} (pos : V → Y) {x y : V} (p : G.Walk x y) :
    dist (pos x) (pos y) ≤ walkDistance pos p := by
  induction p with
  | nil => simp [walkDistance]
  | @cons x z y h p ih =>
    exact (dist_triangle _ (pos z) _).trans (add_le_add le_rfl ih)

section WalkSum

variable [Fintype V] [DecidableEq V]

def spatialWalkWeight {G : SimpleGraph V} (pos : V → Y) (w : V → ℝ) (η : ℝ)
    {x y : V} (p : G.Walk x y) : ℝ :=
  Real.exp (η * walkDistance pos p)*walkVertexWeight G w p

theorem spatialWalkWeight_nonneg {G : SimpleGraph V} (pos : V → Y) (w : V → ℝ) (η : ℝ)
    (hw : ∀ i, 0 ≤ w i) {x y : V} (p : G.Walk x y) : 0 ≤ spatialWalkWeight pos w η p :=
  mul_nonneg (Real.exp_nonneg _) (walkVertexWeight_nonneg _ _ hw _)

@[simp] theorem spatialWalkWeight_nil (G : SimpleGraph V) (pos : V → Y) (w : V → ℝ) (η : ℝ) (i : V) :
    spatialWalkWeight pos w η (.nil : G.Walk i i) = w i := by simp [spatialWalkWeight, walkDistance]

theorem spatialWalkWeight_cons {G : SimpleGraph V} (pos : V → Y) (w : V → ℝ) (η : ℝ)
    {x y z : V} (h : G.Adj x y) (p : G.Walk y z) :
    spatialWalkWeight pos w η (.cons h p) =
      (w x*Real.exp (η * dist (pos x) (pos y)))*spatialWalkWeight pos w η p := by
  simp only [spatialWalkWeight, walkDistance, mul_add, Real.exp_add, walkVertexWeight_cons]
  ring

private def endpointWalkSum (G : SimpleGraph V) [DecidableRel G.Adj]
    (pos : V → Y) (w : V → ℝ) (η : ℝ) (Q : Finset V) (m : ℕ) (i : V) : ℝ :=
  ∑ j ∈ Q, ∑ p ∈ G.finsetWalkLength m i j, spatialWalkWeight pos w η p

private theorem endpointWalkSum_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (pos : V → Y) (w : V → ℝ) (η : ℝ) (Q : Finset V) (i : V) :
    endpointWalkSum G pos w η Q 0 i = w i * (if i ∈ Q then 1 else 0) := by
  have he (j : V) : (∑ p ∈ G.finsetWalkLength 0 i j, spatialWalkWeight pos w η p) =
      if j = i then w i else 0 := by
    by_cases hij : j = i
    · subst j
      simp [SimpleGraph.finsetWalkLength]
    · simp [SimpleGraph.finsetWalkLength, Ne.symm hij, hij]
  simp only [endpointWalkSum, he, Finset.sum_ite_eq']
  split_ifs <;> simp

private theorem endpointWalkSum_succ_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (pos : V → Y) (w : V → ℝ) (η : ℝ) (Q : Finset V) (hw : ∀ i, 0 ≤ w i)
    (m : ℕ) (i : V) :
    endpointWalkSum G pos w η Q (m+1) i ≤
      ∑ k : G.neighborSet i, (w i*Real.exp (η * dist (pos i) (pos k))) *
        endpointWalkSum G pos w η Q m k := by
  have hstep (j : V) :
      (∑ p ∈ G.finsetWalkLength (m+1) i j, spatialWalkWeight pos w η p) ≤
        ∑ k : G.neighborSet i, (w i*Real.exp (η * dist (pos i) (pos k))) *
          (∑ p ∈ G.finsetWalkLength m k j, spatialWalkWeight pos w η p) := by
    rw [SimpleGraph.finsetWalkLength]
    apply (sum_biUnion_le_of_nonneg _ _ _ (spatialWalkWeight_nonneg pos w η hw)).trans_eq
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.sum_map, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    exact spatialWalkWeight_cons pos w η k.property p
  unfold endpointWalkSum
  apply (Finset.sum_le_sum (fun j _ => hstep j)).trans_eq
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun k _ => (Finset.mul_sum _ _ _).symm)

/-- A supersolution bounds all paths ending in `Q`. The terminal value
is zero away from `Q`, which permits a small budget at auxiliary vertices. -/
theorem spatial_path_sum_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (pos : V → Y) (w H : V → ℝ) (η : ℝ) (Q : Finset V)
    (hw : ∀ i, 0 ≤ w i) (hH : ∀ i, 0 ≤ H i)
    (hrow : ∀ i, (if i ∈ Q then 1 else 0) +
      (∑ k : G.neighborSet i, Real.exp (η * dist (pos i) (pos k))*w k*H k) ≤ H i)
    (i : V) : (∑ j ∈ Q, ∑ p : G.Path i j, spatialWalkWeight pos w η p.val) ≤ w i*H i := by
  have hsum (n : ℕ) (x : V) :
      (∑ m ∈ range n, endpointWalkSum G pos w η Q m x) ≤ w x*H x := by
    induction n generalizing x with
    | zero => simp [mul_nonneg (hw x) (hH x)]
    | succ n ih =>
      rw [Finset.sum_range_succ', endpointWalkSum_zero]
      have hnext : (∑ m ∈ range n, endpointWalkSum G pos w η Q (m+1) x) ≤
          ∑ k : G.neighborSet x, (w x*Real.exp (η * dist (pos x) (pos k))) * (w k*H k) := by
        apply (Finset.sum_le_sum (fun m _ => endpointWalkSum_succ_le G pos w η Q hw m x)).trans
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro k _
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (ih k) (mul_nonneg (hw x) (Real.exp_nonneg _))
      apply (add_le_add hnext le_rfl).trans
      have h := mul_le_mul_of_nonneg_left (hrow x) (hw x)
      rw [mul_add, Finset.mul_sum] at h
      rw [add_comm]
      refine le_trans (le_of_eq ?_) h
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      ring
  calc
    _ ≤ ∑ j ∈ Q, ∑ p ∈ G.finsetWalkLengthLT (Fintype.card V) i j, spatialWalkWeight pos w η p := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum_of_injOn (s := (univ : Finset (G.Path i j)))
        (t := G.finsetWalkLengthLT (Fintype.card V) i j) (g := spatialWalkWeight pos w η) Subtype.val
        (fun a _ b _ hab => Subtype.ext hab)
      · intro p hp
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hp
        exact SimpleGraph.mem_finsetWalkLengthLT_iff.mpr p.property.length_lt
      · intro p hp
        exact le_rfl
      · intro p hp hn
        exact spatialWalkWeight_nonneg pos w η hw p
    _ = ∑ m ∈ range (Fintype.card V), endpointWalkSum G pos w η Q m i := by
      simp only [SimpleGraph.finsetWalkLengthLT, Finset.sum_disjiUnion, endpointWalkSum]
      rw [Finset.sum_comm]
    _ ≤ _ := hsum _ _

end WalkSum

/-- A path through active vertices, with both endpoints charged. -/
def activeWalkConnection {Ω : Type*} (G : SimpleGraph V) (active : Ω → V → Prop) (P Q : Finset V) : Set Ω :=
  {ω | ∃ x ∈ P, ∃ y ∈ Q, ∃ p : G.Walk x y, ∀ v ∈ p.support, active ω v}

/-- A joint tail bound pays each vertex on a simple path once. The
deterministic walk sum then accounts for all connections between the patches. -/
theorem activeWalkConnection_le {Ω : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
    (μ : Measure Ω) [IsFiniteMeasure μ] (G : SimpleGraph V) [DecidableRel G.Adj]
    (active : Ω → V → Prop) (pos : V → Y) (P Q : Finset V) (w H : V → ℝ)
    {η s : ℝ} (hη : 0 ≤ η) (hw : ∀ i, 0 ≤ w i) (hH : ∀ i, 0 ≤ H i)
    (hrow : ∀ i, (if i ∈ Q then 1 else 0) +
      (∑ k : G.neighborSet i, Real.exp (η * dist (pos i) (pos k))*w k*H k) ≤ H i)
    (hsep : ∀ i ∈ P, ∀ j ∈ Q, s ≤ dist (pos i) (pos j))
    (htail : ∀ S : Finset V, μ.real {ω | ∀ i ∈ S, active ω i} ≤ ∏ i ∈ S, w i) :
    μ.real (activeWalkConnection G active P Q) ≤ Real.exp (-η*s) * ∑ i ∈ P, w i*H i := by
  let A := Σ x : P, Σ y : Q, G.Path x y
  let E (a : A) : Set Ω := {ω | ∀ v ∈ a.2.2.val.support.toFinset, active ω v}
  have hcover : activeWalkConnection G active P Q ⊆ ⋃ a : A, E a := by
    rintro ω ⟨x, hx, y, hy, p, hp⟩
    exact Set.mem_iUnion.mpr ⟨⟨⟨x,hx⟩,⟨y,hy⟩,p.toPath⟩,
      fun v hv => hp v (p.support_toPath_subset_support (List.mem_toFinset.mp hv))⟩
  have hE (a : A) : μ.real (E a) ≤ Real.exp (-η*s) * spatialWalkWeight pos w η a.2.2.val := by
    apply (htail _).trans
    rw [List.prod_toFinset _ a.2.2.property.support_nodup]
    change walkVertexWeight G w a.2.2.val ≤ _
    have hd := (hsep a.1 a.1.property a.2.1 a.2.1.property).trans (dist_le_walkDistance pos a.2.2.val)
    have he : 1 ≤ Real.exp (-η*s)*Real.exp (η * walkDistance pos a.2.2.val) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith only [mul_le_mul_of_nonneg_left hd hη])
    simpa only [one_mul, spatialWalkWeight, mul_assoc] using
      mul_le_mul_of_nonneg_right he (walkVertexWeight_nonneg G w hw a.2.2.val)
  calc
    _ ≤ μ.real (⋃ a : A, E a) := measureReal_mono hcover
    _ ≤ ∑ a : A, μ.real (E a) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ a : A, Real.exp (-η*s) * spatialWalkWeight pos w η a.2.2.val :=
      Finset.sum_le_sum (fun a _ => hE a)
    _ = Real.exp (-η*s) * (∑ i ∈ P, ∑ j ∈ Q, ∑ p : G.Path i j, spatialWalkWeight pos w η p.val) := by
      rw [← Finset.mul_sum]
      simp only [A, Fintype.sum_sigma]
      congr 1
      calc
        (∑ i : P, ∑ j : Q, ∑ p : G.Path i j, spatialWalkWeight pos w η p.val) =
            ∑ i : P, ∑ j ∈ Q, ∑ p : G.Path i j, spatialWalkWeight pos w η p.val :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_coe_sort Q
            (fun j : V => ∑ p : G.Path i j, spatialWalkWeight pos w η p.val))
        _ = _ := Finset.sum_coe_sort P
          (fun i : V => ∑ j ∈ Q, ∑ p : G.Path i j, spatialWalkWeight pos w η p.val)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => spatial_path_sum_le G pos w H η Q hw hH hrow i) (Real.exp_nonneg _)

section Incidence

variable {X J : Type*}

/-- The ordinary graph edges and the incidence edges of auxiliary labels.
Auxiliary vertices have no edges to each other. -/
def incidenceGraph (G : SimpleGraph X) (K : J → Finset X) : SimpleGraph (X ⊕ J) where
  Adj x y := match x, y with
    | .inl x, .inl y => G.Adj x y
    | .inl x, .inr a => x ∈ K a
    | .inr a, .inl x => x ∈ K a
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (x|a) (y|b) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (x|a) h
    · exact G.irrefl h
    · exact h⟩

/-- A sign connection lifts to a path of failed roots and active flags.
Each sign in a mark or flag support must have a failed root witness at the
corresponding patch. Witnesses of the same sign are joined by short walks
that stay among the failed roots. -/
theorem activeWalkConnection_of_sign_connection {Ω C : Type*}
    (G : SimpleGraph X) (K : J → Finset X) (bad : Ω → Finset X) (z : Ω × (J → Bool))
    (component : X → C) (W : J → Finset C) (P Q : Finset C) (P' Q' : Finset X)
    (hcomponent : ∀ x ∈ bad z.1, ∀ y ∈ bad z.1, component x = component y →
      ∃ p : G.Walk x y, ∀ v ∈ p.support, v ∈ bad z.1)
    (hP : ∀ c ∈ P, ∃ x ∈ P', x ∈ bad z.1 ∧ component x = c)
    (hQ : ∀ c ∈ Q, ∃ x ∈ Q', x ∈ bad z.1 ∧ component x = c)
    (hW : ∀ a, z.2 a = true → ∀ c ∈ W a, ∃ x ∈ K a, x ∈ bad z.1 ∧ component x = c)
    (hc : ReplicaSwitching.connects W z.2 P Q) :
    z ∈ activeWalkConnection (incidenceGraph G K) (combinedActivation bad)
      (P'.map Function.Embedding.inl) (Q'.map Function.Embedding.inl) := by
  let Γ := incidenceGraph G K
  let embed : G →g Γ := ⟨Sum.inl, fun h => h⟩
  have hshort (x y : X) (hx : x ∈ bad z.1) (hy : y ∈ bad z.1) (he : component x = component y) :
      ∃ p : Γ.Walk (.inl x) (.inl y), ∀ v ∈ p.support, combinedActivation bad z v := by
    obtain ⟨p,hp⟩ := hcomponent x hx y hy he
    refine ⟨p.map embed, ?_⟩
    intro v hv
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hv
    obtain ⟨i,hi,rfl⟩ := hv
    exact hp i hi
  have hlift {c d : C} (p : (ReplicaSwitching.bondGraph W z.2).Walk c d) :
      ∀ x ∈ bad z.1, ∀ y ∈ bad z.1, component x = c → component y = d →
        ∃ q : Γ.Walk (.inl x) (.inl y), ∀ v ∈ q.support, combinedActivation bad z v := by
    induction p with
    | nil =>
      intro x hx y hy hxc hyc
      exact hshort x y hx hy (hxc.trans hyc.symm)
    | @cons c e d h p ih =>
      intro x hx y hy hxc hyd
      obtain ⟨_, a, ha, hc, he⟩ := h
      obtain ⟨u, hu, huB, huc⟩ := hW a ha c hc
      obtain ⟨v, hv, hvB, hve⟩ := hW a ha e he
      obtain ⟨px, hpx⟩ := hshort x u hx huB (hxc.trans huc.symm)
      obtain ⟨py, hpy⟩ := ih v hvB y hy hve hyd
      let q := SimpleGraph.Walk.cons (show Γ.Adj (.inl u) (.inr a) from hu)
        (.cons (show Γ.Adj (.inr a) (.inl v) from hv) py)
      refine ⟨px.append q, ?_⟩
      intro w hw
      rcases (SimpleGraph.Walk.mem_support_append_iff px q).mp hw with h | h
      · exact hpx w h
      · simp only [q, SimpleGraph.Walk.support_cons, List.mem_cons] at h
        rcases h with rfl | rfl | h
        · exact huB
        · exact ha
        · exact hpy w h
  obtain ⟨c, hc, d, hd, ⟨p⟩⟩ := hc
  obtain ⟨x, hx, hxB, hxc⟩ := hP c hc
  obtain ⟨y, hy, hyB, hyd⟩ := hQ d hd
  obtain ⟨q, hq⟩ := hlift p x hxB y hyB hxc hyd
  exact ⟨.inl x, mem_map.mpr ⟨x,hx,rfl⟩, .inl y, mem_map.mpr ⟨y,hy,rfl⟩, q, hq⟩

theorem sum_neighborSet (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (i : V) (f : V → ℝ) : (∑ k : G.neighborSet i, f k) = ∑ k, if G.Adj i k then f k else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (p := G.Adj i) (univ.filter (G.Adj i)) (fun _ => by simp) f).symm

/-- The auxiliary labels enter the root budget only after a return to a
root. Their exit mass can therefore exceed the allowed root row norm. -/
theorem incidence_connection_le {Ω : Type*} [MeasurableSpace Ω]
    [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
    (μ : Measure Ω) [IsFiniteMeasure μ] (G : SimpleGraph X) [DecidableRel G.Adj]
    (K : J → Finset X) (active : Ω → X ⊕ J → Prop) (pos : X ⊕ J → Y)
    (P Q : Finset X) (b : J → ℝ) {ρ η D s : ℝ}
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hb : ∀ a, 0 ≤ b a) (hsmall : ρ*D < 1)
    (hrow : ∀ x : X,
      (∑ y : G.neighborSet x, Real.exp (η * dist (pos (.inl x)) (pos (.inl y)))) +
        (∑ a : J, if x ∈ K a then
          Real.exp (η * dist (pos (.inl x)) (pos (.inr a)))*b a *
            (∑ y ∈ K a, Real.exp (η * dist (pos (.inr a)) (pos (.inl y)))) else 0) ≤ D)
    (hsep : ∀ x ∈ P, ∀ y ∈ Q, s ≤ dist (pos (.inl x)) (pos (.inl y)))
    (htail : ∀ S : Finset (X ⊕ J), μ.real {ω | ∀ v ∈ S, active ω v} ≤
        ∏ v ∈ S, Sum.elim (fun _ => ρ) b v) :
    μ.real (activeWalkConnection (incidenceGraph G K) active
        (P.map Function.Embedding.inl) (Q.map Function.Embedding.inl)) ≤
      Real.exp (-η*s)*((P.card : ℝ)*ρ/(1-ρ*D)) := by
  let Γ := incidenceGraph G K
  let c : ℝ := 1/(1-ρ*D)
  let t (a : J) := ∑ y ∈ K a, Real.exp (η * dist (pos (.inr a)) (pos (.inl y)))
  let H : X ⊕ J → ℝ := Sum.elim (fun _ => c) (fun a => ρ*c*t a)
  let w : X ⊕ J → ℝ := Sum.elim (fun _ => ρ) b
  let E (v k : X ⊕ J) := Real.exp (η * dist (pos v) (pos k))
  let Q' := Q.map (Function.Embedding.inl : X ↪ X ⊕ J)
  have hc : 0 ≤ c := (one_div_pos.mpr (sub_pos.mpr hsmall)).le
  have ht (a : J) : 0 ≤ t a := sum_nonneg (fun _ _ => Real.exp_nonneg _)
  have hH : ∀ k, 0 ≤ H k := by
    rintro (x|a)
    · exact hc
    · exact mul_nonneg (mul_nonneg hρ hc) (ht a)
  have hw : ∀ k, 0 ≤ w k := by
    rintro (x|a)
    · exact hρ
    · exact hb a
  have hΓ (v : X ⊕ J) : (if v ∈ Q' then 1 else 0) +
      (∑ k : Γ.neighborSet v, E v k * w k * H k) ≤ H v := by
    cases v with
    | inl x =>
      have he : (∑ k : Γ.neighborSet (.inl x), E (.inl x) k*w k*H k) =
          (ρ*c)*((∑ y : G.neighborSet x, E (.inl x) (.inl y)) +
            (∑ a : J, if x ∈ K a then E (.inl x) (.inr a)*b a*t a else 0)) := by
        rw [sum_neighborSet Γ (.inl x) (fun k => E (.inl x) k*w k*H k), Fintype.sum_sum_type, mul_add]
        congr 1
        · rw [sum_neighborSet G x (fun k => E (.inl x) (.inl k)), Finset.mul_sum]
          apply sum_congr rfl
          intro y _
          by_cases hy : G.Adj x y
          · simp [Γ, incidenceGraph, hy, H, w]
            ring
          · simp [Γ, incidenceGraph, hy]
        · rw [Finset.mul_sum]
          apply sum_congr rfl
          intro a _
          by_cases ha : x ∈ K a
          · simp [Γ, incidenceGraph, ha, H, w]
            ring
          · simp [Γ, incidenceGraph, ha]
      rw [he]
      have h := mul_le_mul_of_nonneg_left (hrow x) (mul_nonneg hρ hc)
      change ρ*c * _ ≤ ρ*c*D at h
      have hQ : (if Sum.inl x ∈ Q' then (1:ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      change _ ≤ c
      have hC : 1+(ρ*c)*D = c := by
        dsimp only [c]
        field_simp [(sub_pos.mpr hsmall).ne']
        ring
      exact (add_le_add hQ h).trans_eq hC
    | inr a =>
      have he : (∑ k : Γ.neighborSet (.inr a), E (.inr a) k*w k*H k) = ρ*c*t a := by
        rw [sum_neighborSet Γ (.inr a) (fun k => E (.inr a) k*w k*H k), Fintype.sum_sum_type]
        simp only [Γ, incidenceGraph, ite_false, Finset.sum_const_zero, add_zero]
        change (∑ y : X, if y ∈ K a then E (.inr a) (.inl y)*ρ*c else 0) = _
        rw [← Finset.sum_filter, filter_mem_eq_inter, univ_inter]
        simp only [t, E, Finset.mul_sum]
        exact sum_congr rfl (fun _ _ => by ring)
      have hQ : (Sum.inr a : X ⊕ J) ∉ Q' := by simp [Q']
      rw [ite_eq_right hQ, zero_add, he]
      exact le_rfl
  have hs (i : X ⊕ J) (hi : i ∈ P.map (Function.Embedding.inl : X ↪ X ⊕ J))
      (k : X ⊕ J) (hk : k ∈ Q') :
      s ≤ dist (pos i) (pos k) := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hk
    exact hsep x hx y hy
  have h := activeWalkConnection_le μ Γ active pos (P.map Function.Embedding.inl) Q' w H
    hη hw hH hΓ hs htail
  simpa only [Finset.sum_map, Function.Embedding.inl_apply, H, w, Sum.elim_inl, Finset.sum_const,
    nsmul_eq_mul, c, div_eq_mul_inv, one_mul, mul_assoc] using h

end Incidence

end Mettapedia.ProbabilityTheory.FiniteWitnesses
