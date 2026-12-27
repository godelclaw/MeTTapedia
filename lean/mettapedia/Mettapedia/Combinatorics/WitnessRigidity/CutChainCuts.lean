import Mettapedia.Combinatorics.WitnessRigidity.CutChainCoordinates

/-!
# Which blocks have no product vector among their continuation slices?
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CutChain
open Finset Submodule Module
open scoped Classical

variable {K I J T : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype J] [Fintype T]

noncomputable section

def joinAt (s : Finset I) (x y : I → J) : I → J :=
  fun i => if i ∈ s then x i else y i

def flatten (F : (I → J) → K) (s : Finset I) : Matrix (I → J) (I → J) K :=
  Matrix.of fun x y => F (joinAt s x y)

def width (F : (I → J) → K) (s : Finset I) := (flatten F s).rank

def sectionOf (F : (I → J) → K) (s : Finset I) (y x : I → J) :=
  F (joinAt s x y)

def productOn (s : Finset I) (a : I → J → K) (x : I → J) :=
  ∏ i ∈ s, a i (x i)

/-- The column space of this cut contains no nonzero pure tensor. -/
def Excludes (F : (I → J) → K) (s : Finset I) : Prop :=
  ∀ a : I → J → K, productOn s a ≠ 0 →
    productOn s a ∉ span K (Set.range (sectionOf F s))

theorem separates {F : (I → J) → K} {s : Finset I} (h : Excludes F s)
    {a : I → J → K} (g : productOn s a ≠ 0) :
    ∃ c : (I → J) → K, (∑ x, c x * productOn s a x) ≠ 0 ∧
      ∀ y, ∑ x, c x * sectionOf F s y x = 0 := by
  obtain ⟨p,u,v⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (h a g) inferInstance
  let b := Pi.basisFun K (I → J)
  refine ⟨fun x => p (b x),?_⟩
  have e (w : (I → J) → K) : ∑ x, p (b x) * w x = p w := by
    have d := congrArg p (b.sum_repr w)
    simp only [map_sum,map_smul,smul_eq_mul] at d
    exact (sum_congr rfl fun x _ => mul_comm _ _).trans d
  constructor
  · rw [e]
    exact u
  intro y
  rw [e]
  have z : p (sectionOf F s y) ∈ (span K (Set.range (sectionOf F s))).map p :=
    ⟨_,subset_span (Set.mem_range_self y),rfl⟩
  rwa [v,mem_bot] at z

theorem width_rows (F : (I → J) → K) (s : Finset I) :
    width F s = finrank K (span K (Set.range (fun x y => F (joinAt s x y)))) := by
  rw [width,← Matrix.rank_transpose,Matrix.rank_eq_finrank_span_cols]
  rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.CutChain
