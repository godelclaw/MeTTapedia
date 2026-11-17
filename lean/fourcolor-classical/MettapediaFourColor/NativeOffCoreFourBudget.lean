import MettapediaFourColor.NativeOffCoreFourDegree

/-!
# The curvature frame survives an off-core fold

The original marker is retained. The merged pair lies beside that marker,
and the other unmerged opposite neighbour is linked to it by the blocking
edge. Consequently every remote output vertex retains its whole native
degree. The total odd budget drops by two exactly when both merged
vertices were odd, and otherwise stays unchanged.
-/
namespace FourColor.NativeOffCoreFourBudget

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianFourStar
open NativeOffCoreFourDegree

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

theorem marker_balance (a b : V) :
    (NativeCoreParity.oddOutside R a).card + (if Odd (degree R a) then 1 else 0) =
    (NativeCoreParity.oddOutside R b).card + (if Odd (degree R b) then 1 else 0) := by
  let all := Finset.univ.filter (fun x : V => Odd (degree R x))
  have erased (x : V) : NativeCoreParity.oddOutside R x = all.erase x := by
    ext v
    simp [NativeCoreParity.oddOutside,all]
  have count (x : V) : (all.erase x).card + (if Odd (degree R x) then 1 else 0) =
      all.card := by
    by_cases odd : Odd (degree R x)
    · have member : x ∈ all := Finset.mem_filter.mpr ⟨Finset.mem_univ _,odd⟩
      simpa only [ite_eq_left odd] using Finset.card_erase_add_one member
    · have absent : x ∉ all := by simpa only [all,Finset.mem_filter,
        Finset.mem_univ,true_and] using odd
      simp only [ite_eq_right odd,Nat.add_zero,Finset.erase_eq_of_notMem absent]
  rw [erased,erased,count,count]

variable (d : R.D) (geometry : Geometry R) (four : degree R (R.vertOf d) = 4)
  (minimum : ∀ v, 3 ≤ degree R v) (legal : LegalPair R d)

local notation "S" => reduced R d geometry four minimum legal
local notation "q" => vertexLabel R d legal
local notation "m" => q (neighbour R d 0)
local notation "c" => neighbour R d 1
local notation "C" => q c

theorem odd_budget_exact :
    (NativeCoreParity.oddOutside S C).card +
      (if Odd (degree R (neighbour R d 0)) ∧ Odd (degree R (neighbour R d 2))
        then 2 else 0) = (NativeCoreParity.oddOutside R c).card := by
  have oldChange := marker_balance R c (neighbour R d 0)
  have newChange := marker_balance S C m
  have lost := NativeCoreParity.four_budget_exact R d geometry four minimum legal
  have coreParity := NativeCoreParity.four_parity R d geometry four minimum legal C
    (odd_away R d geometry four legal 1 (Or.inl rfl))
  change Odd (degree S C) ↔ Odd (degree R (label R d c)) at coreParity
  rw [odd_label R d geometry four 1 (Or.inl rfl)] at coreParity
  have balance := merged_degree R d geometry four minimum legal
  have mergeParity : Odd (degree S m) ↔
      Odd (degree R (neighbour R d 0) + degree R (neighbour R d 2)) := by
    simp only [Nat.odd_iff]
    omega
  simp only [coreParity,mergeParity,Nat.odd_add,← Nat.not_odd_iff_even] at newChange
  by_cases first : Odd (degree R (neighbour R d 0)) <;>
    by_cases second : Odd (degree R (neighbour R d 2)) <;>
    simp [first,second] at oldChange newChange lost ⊢ <;> omega

theorem odd_budget : (NativeCoreParity.oddOutside S C).card ≤
    (NativeCoreParity.oddOutside R c).card := by
  have count := odd_budget_exact R d geometry four minimum legal
  omega

theorem remote_degree
    (blocked : (rotationPrimalGraph R).Adj c (neighbour R d 3))
    (v : FoldVertex R d) (away : v ≠ C)
    (remote : ¬ (rotationPrimalGraph S).Adj C v) : degree S v = degree R v.val := by
  have notMerged : v ≠ m := by
    intro same
    exact remote (same ▸ (NativeCoreFourFold.remaining_rim R d geometry four minimum legal).1.symm)
  have notOne : label R d c ≠ v.val := by
    intro same
    exact away (Subtype.ext same.symm)
  have notThree : label R d (neighbour R d 3) ≠ v.val := by
    intro same
    have equal : q (neighbour R d 3) = v := Subtype.ext same
    exact remote (equal ▸ blocking_edge R d geometry four minimum legal blocked)
  have balance := NativeCoreFourUpper.degree_balance R d geometry four minimum legal v notMerged
  simpa only [ite_eq_right notOne,ite_eq_right notThree,Nat.mul_zero,Nat.add_zero] using balance

theorem remote_minimum
    (blocked : (rotationPrimalGraph R).Adj c (neighbour R d 3))
    (old : ∀ v, v ≠ c → ¬ (rotationPrimalGraph R).Adj c v → 5 ≤ degree R v) :
    ∀ v, v ≠ C → ¬ (rotationPrimalGraph S).Adj C v → 5 ≤ degree S v := by
  intro v away remote
  have oldRemote : ¬ (rotationPrimalGraph R).Adj c v.val := by
    intro edge
    have kept := edge_preserved_away R d geometry four minimum legal
      (neighbour_away R d 1) v.property.1 edge
    have fixed : q v.val = v := Subtype.ext (label_retained R d v)
    rw [fixed] at kept
    exact remote kept
  rw [remote_degree R d geometry four minimum legal blocked v away remote]
  exact old v.val (original_away R d geometry four legal v away) oldRemote

end
end FourColor.NativeOffCoreFourBudget
