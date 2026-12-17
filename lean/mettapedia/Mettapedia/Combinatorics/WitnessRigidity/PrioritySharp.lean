import Mettapedia.Combinatorics.WitnessRigidity.PriorityGreedy

/-!
# Private witnesses for the whole rank difference

When every single equation from a reading space is available,
the rank difference bound is attainable for every domain and
every relatively closed solution set. Dualize a basis chosen
from the actual point evaluations.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Priority

variable {X W K : Type*} [Field K] [AddCommGroup W] [Module K W]
  {D E : Set X} {V : Submodule K (X → K)}

open Module

theorem private_basis [Module.Finite K W]
    (e : W →ₗ[K] (X → K)) (inj : Function.Injective e) :
    ∃ (v : Fin (finrank K W) → W) (x : Fin (finrank K W) → X),
      (∀ i j, e (v i) (x j) = if i = j then 1 else 0) ∧
      ∀ a, (∀ i, e (v i) a = 0) → ∀ w, e w a = 0 := by
  classical
  let L : X → Dual K W := fun x => (LinearMap.proj x).comp e
  have full : Submodule.span K (Set.range L) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro w hw
    have ne : e w ≠ 0 := fun h => hw (inj (h.trans (map_zero e).symm))
    obtain ⟨x,hx⟩ := Function.ne_iff.mp ne
    exact ⟨_,⟨x,rfl⟩,hx⟩
  obtain ⟨A,t,_,eq,ind⟩ := exists_linearIndependent' K L
  let b := Basis.mk ind (eq.trans full).ge
  let r := b.indexEquiv (finBasis K W).dualBasis
  let B := b.reindex r
  let v (i) := (evalEquiv K W).symm (B.coord i)
  have he (j) : B j = L (t (r.symm j)) := by
    rw [show B = b.reindex r from rfl,Basis.reindex_apply]
    exact Basis.mk_apply _ _ _
  have private_eq (i j) : e (v i) (t (r.symm j)) = if i = j then 1 else 0 := by
    change L _ (v i) = _
    rw [← he]
    unfold v
    rw [apply_evalEquiv_symm_apply,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
    simp only [eq_comm]
  refine ⟨v,fun j => t (r.symm j),private_eq,?_⟩
  intro a ha w
  have eqL : L a = 0 := by
    have hz : B.repr (L a) = 0 := by
      ext i
      change B.coord i (L a) = 0
      rw [← apply_evalEquiv_symm_apply]
      exact ha i
    exact B.repr.injective (hz.trans (map_zero B.repr).symm)
  exact congrArg (fun u : Dual K W => u w) eqL

def ClosedOn (V : Submodule K (X → K)) (D E : Set X) :=
  E ⊆ D ∧ ∀ x ∈ D, (∀ f ∈ V, (∀ y ∈ E, f y = 0) → f x = 0) → x ∈ E

theorem Certifies.closed {I : Type*} {B : I → X → Prop} {S : Finset I}
    (h : Certifies V B D S) : ClosedOn V D (solutions B D S) := by
  refine ⟨fun _ a => a.1,fun x hx c => ⟨hx,?_⟩⟩
  intro i hi b
  obtain ⟨f,r,nz,ok⟩ := h i hi x hx b
  exact nz (c f r (fun y hy => ok y hy.1 (hy.2 i hi)))

theorem ClosedOn.private_eqs [Module.Finite K V] (h : ClosedOn V D E) :
    ∃ (r : ℕ) (u : Fin r → X → K) (x : Fin r → X),
      r + rankOn V E = rankOn V D ∧ (∀ i, u i ∈ V) ∧ (∀ i, x i ∈ D) ∧
      (∀ i j, u i (x j) = if i = j then 1 else 0) ∧
      ∀ a, a ∈ E ↔ a ∈ D ∧ ∀ i, u i a = 0 := by
  let R := restrictOn V h.1
  let e := (evaluateOn V D).range.subtype.comp R.ker.subtype
  have inj : Function.Injective e :=
    (evaluateOn V D).range.subtype_injective.comp R.ker.subtype_injective
  obtain ⟨v,x,eval,span⟩ := private_basis (X := D) (K := K) (W := R.ker) e inj
  choose q hq using fun i => (v i).val.property
  have coincide (i) (a : D) : (q i).val a = e (v i) a := congrFun (hq i) a
  refine ⟨_,fun i => (q i).val,fun j => (x j).val,?_,fun i => (q i).property,
    fun j => (x j).property,fun i j => (coincide _ _).trans (eval i j),?_⟩
  · rw [add_comm]
    unfold rankOn
    rw [← range_restrict V h.1]
    exact LinearMap.finrank_range_add_finrank_ker R
  intro a
  constructor
  · intro ha
    refine ⟨h.1 ha,fun i => (coincide i ⟨a,h.1 ha⟩).trans ?_⟩
    exact congrFun (LinearMap.mem_ker.mp (v i).property) ⟨a,ha⟩
  rintro ⟨ha,z⟩
  apply h.2 a ha
  intro f hf ok
  let g : (evaluateOn V D).range := ⟨_,⟨f,hf⟩,rfl⟩
  have hz : g ∈ R.ker := LinearMap.mem_ker.mpr (funext fun y => ok _ y.property)
  exact span ⟨a,ha⟩ (fun i => (coincide i _).symm.trans (z i)) ⟨g,hz⟩

/-- Even preserving the solution set alone after fewer than k deletions
can require the entire rank difference times k. Names are distinct even
when their equations coincide. -/
theorem ClosedOn.sharp [Module.Finite K V] (h : ClosedOn V D E) {k : ℕ} (p : 0 < k) :
    ∃ (r : ℕ) (u : Fin r → X → K),
      r + rankOn V E = rankOn V D ∧ (∀ i, u i ∈ V) ∧
      let B := fun i : Fin r × Fin k => fun x => u i.1 x ≠ 0
      solutions B D univ = E ∧
      ∀ T, (∀ A : Finset (Fin r × Fin k), A.card < k →
          solutions B D (univ \ A) = solutions B D (T \ A)) →
        T.card = k * r := by
  obtain ⟨r,u,x,rank,read,valid,ev,ok⟩ := h.private_eqs
  refine ⟨r,u,rank,read,?_⟩
  let B := fun i : Fin r × Fin k => fun a => u i.1 a ≠ 0
  constructor
  · ext a
    rw [ok]
    refine and_congr_right (fun _ => ⟨fun f i => ?_,fun f j _ => ?_⟩)
    · exact not_not.mp (f (i,⟨0,p⟩) (mem_univ _))
    exact not_not.mpr (f j.1)
  intro T keep
  have full : T = univ := by
    apply eq_univ_of_forall
    rintro ⟨i,t⟩
    by_contra miss
    let A := (univ.erase t).image (fun s => (i,s))
    have small : A.card < k := card_image_le.trans_lt (by
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega)
    have good : x i ∈ solutions B D (T \ A) := by
      refine ⟨valid _,?_⟩
      rintro ⟨j,s⟩ hj bad
      have e : j = i := by
        by_contra ne
        exact bad ((ev j i).trans (ite_eq_right ne))
      subst j
      have ne : s ≠ t := fun eq => miss (eq ▸ (mem_sdiff.mp hj).1)
      exact (mem_sdiff.mp hj).2 (mem_image.mpr
        ⟨s,mem_erase.mpr ⟨ne,mem_univ _⟩,rfl⟩)
    rw [← show solutions B D (univ \ A) = _ from keep A small] at good
    have ne : (i,t) ∉ A := by simp [A]
    exact good.2 (i,t) (mem_sdiff.mpr ⟨mem_univ _,ne⟩)
      (by change u i (x i) ≠ 0; simp [ev])
  simp [full,mul_comm]

end Priority

end Mettapedia.Combinatorics.WitnessRigidity
