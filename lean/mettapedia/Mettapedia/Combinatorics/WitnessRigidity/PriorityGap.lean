import Mettapedia.Combinatorics.WitnessRigidity.PriorityRank

/-!
# Subtracting the rank on common solutions

Only the part of the readings visible on the current domain
and vanishing on all its solutions can certify necessary failures.
The difference of restriction ranks measures exactly this space.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Priority

variable {I X : Type*} [LinearOrder I] {B : I → X → Prop} {D E : Set X}
  {S T U A : Finset I} {x : X} {i j : I} {k m : ℕ}
variable {K : Type*} [Field K] {V : Submodule K (X → K)}

open LinearMap Module

def evaluateOn (V : Submodule K (X → K)) (D : Set X) : V →ₗ[K] (D → K) where
  toFun f x := f.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def rankOn (V : Submodule K (X → K)) (D : Set X) :=
  finrank K (evaluateOn V D).range

def restrictOn (V : Submodule K (X → K)) (sub : E ⊆ D) :
    (evaluateOn V D).range →ₗ[K] (E → K) where
  toFun g x := g.val ⟨x,sub x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem range_restrict (V : Submodule K (X → K)) (sub : E ⊆ D) :
    (restrictOn V sub).range = (evaluateOn V E).range := by
  ext u
  constructor
  · rintro ⟨⟨g,f,rfl⟩,rfl⟩
    exact ⟨f,rfl⟩
  rintro ⟨f,rfl⟩
  exact ⟨⟨_,f,rfl⟩,rfl⟩

theorem Chain.gap [Module.Finite K V] (c : Chain B D U)
    (u : U ⊆ S) (h : Certifies V B D S)
    (sub : E ⊆ D) (good : ∀ i ∈ S, ∀ x ∈ E, ¬ B i x) :
    U.card + rankOn V E ≤ rankOn V D := by
  let R := restrictOn V sub
  choose x hx hb prev using fun i : U => c i i.property
  choose f read hit z using fun i : U => h i (u i.property) (x i) (hx i) (hb i)
  let v (i : U) : (evaluateOn V D).range := ⟨_,⟨f i,read i⟩,rfl⟩
  have vanish (i) : v i ∈ R.ker := by
    apply LinearMap.mem_ker.mpr
    funext a
    exact z i a (sub a.property) (good _ (u i.property) _ a.property)
  let W := R.ker.map (evaluateOn V D).range.subtype
  have hw (i) : (v i).val ∈ W := ⟨v i,vanish i,rfl⟩
  have indep := triangular (V := W) (fun i => ⟨_,hw i⟩) (fun i => ⟨x i,hx i⟩)
    hit (fun i j lt => z j _ (hx i) (prev i j j.property lt))
  have le : U.card ≤ finrank K R.ker := by
    simpa using indep.fintype_card_le_finrank.trans
      (Submodule.finrank_map_le _ _)
  have he : rankOn V E + finrank K R.ker = rankOn V D := by
    unfold rankOn
    rw [← range_restrict V sub]
    exact LinearMap.finrank_range_add_finrank_ker R
  omega

def solutions (B : I → X → Prop) (D : Set X) (S : Finset I) :=
  {x | x ∈ D ∧ ∀ i ∈ S, ¬ B i x}

theorem Certifies.gap [Module.Finite K V] (h : Certifies V B D S) (k : ℕ) :
    (core B D k S).card + k * rankOn V (solutions B D S) ≤ k * rankOn V D := by
  induction k with
  | zero =>
    have e : core B D 0 S = ∅ := by ext; simp [mem_core]
    simp [e]
  | succ k ih =>
    have sub : core B D k S ⊆ core B D (k+1) S :=
      core_mono (Set.Subset.refl _) (by omega)
    have le := (layer_chain (k := k)).gap (sdiff_subset.trans core_subset) h
      (E := solutions B D S) (fun _ hx => hx.1) (fun i hi _ hx => hx.2 i hi)
    rw [← card_sdiff_add_card_eq_card sub,Nat.succ_mul,Nat.succ_mul]
    omega

theorem rankOn_le [Module.Finite K V] : rankOn V D ≤ finrank K V :=
  (evaluateOn V D).finrank_range_le

theorem rankOn_pos [Module.Finite K V] (pt : x ∈ D)
    (one : (fun _ : X => (1:K)) ∈ V) : 1 ≤ rankOn V D := by
  apply Submodule.one_le_finrank_iff.mpr
  intro e
  have m : (fun _ : D => (1:K)) ∈ (evaluateOn V D).range := ⟨⟨_,one⟩,rfl⟩
  rw [e,Submodule.mem_bot] at m
  exact one_ne_zero (congrFun m ⟨x,pt⟩)

theorem Certifies.satisfiable [Module.Finite K V] (h : Certifies V B D S) (k : ℕ)
    (one : (fun _ : X => (1:K)) ∈ V) (sat : (solutions B D S).Nonempty) :
    (core B D k S).card + k ≤ k * finrank K V := by
  obtain ⟨a,ok⟩ := sat
  have p := Nat.mul_le_mul_left k (rankOn_pos ok one)
  rw [mul_one] at p
  exact (Nat.add_le_add_left p _).trans
    ((h.gap k).trans (Nat.mul_le_mul_left k rankOn_le))

end Priority

end Mettapedia.Combinatorics.WitnessRigidity
