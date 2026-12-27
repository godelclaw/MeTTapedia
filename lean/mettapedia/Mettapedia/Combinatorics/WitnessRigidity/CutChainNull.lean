import Mettapedia.Combinatorics.WitnessRigidity.CutChainReadout

/-!
# Multipliers from tests invisible to every completion of a block
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CutChain
open Finset Submodule Module
open scoped Classical

variable {K I J T : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype J] [Fintype T]

noncomputable section

variable {F : (I → J) → K} {c : T → K} {a : T → I → J → K} {s b : Finset I}

def multiplier (a : T → I → J → K) (b : Finset I) (w : (I → J) → K) : T → K :=
  ∑ x, w x • eval a b x

omit [Fintype I] [Fintype J] in
theorem nested (b s : Finset I) (x y z : I → J) :
    joinAt (b ∪ s) (joinAt b x y) z = joinAt b x (joinAt s y z) := by
  funext i
  by_cases e : i ∈ b
  · simp [joinAt,e]
  simp [joinAt,e]

theorem vanish (h : Represents F c a) (d : Disjoint b s)
    {w : (I → J) → K} (e : ∀ y, ∑ x, w x * sectionOf F b y x = 0)
    (y : I → J) :
    multiplier a b w * eval a s y ∈
      partialSpace a (b ∪ s) ⊓ LinearMap.ker (readout c a (b ∪ s)) := by
  unfold multiplier
  rw [sum_mul]
  simp_rw [smul_mul_assoc,combine a d]
  constructor
  · exact sum_mem fun x _ => Submodule.smul_mem _ _ (subset_span (Set.mem_range_self _))
  apply LinearMap.mem_ker.mpr
  rw [map_sum]
  ext z
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,read h,nested b s,Pi.zero_apply]
  exact e (joinAt s y z)

theorem local_step (h : Represents F c a) (d : Disjoint b s) (e : Excludes F b) :
    Local (partialSpace a s)
      (partialSpace a (b ∪ s) ⊓ LinearMap.ker (readout c a (b ∪ s))) := by
  intro t ht
  have act := visible ht
  obtain ⟨w,u,v⟩ := separates e (active act b)
  refine ⟨multiplier a b w,?_,?_⟩
  · simpa only [multiplier,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,eval,ite_eq_left act] using u
  let L := LinearMap.mulLeft K (multiplier a b w)
  let A := partialSpace a (b ∪ s) ⊓ LinearMap.ker (readout c a (b ∪ s))
  have g : partialSpace a s ≤ A.comap L := by
    refine span_le.mpr ?_
    rintro _ ⟨y,rfl⟩
    exact vanish h d v y
  exact fun _ hx => g hx

end

end Mettapedia.Combinatorics.WitnessRigidity.CutChain
