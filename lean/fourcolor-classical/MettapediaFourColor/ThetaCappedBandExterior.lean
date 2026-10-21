import MettapediaFourColor.ThetaCappedBandQuotient
import MettapediaFourColor.ThetaCappedBandConnectivity

/-!
# The actual exterior remains connected after either cap is opened

Every remaining free port leads directly to its endpoint row. The other
cap and the annular rows use the geometric descending tree. Thus both
carrier guards are supplied uniformly, independently of noncolourability.
-/

namespace FourColor.ThetaCappedBand

open SimpleGraph

set_option backward.isDefEq.respectTransparency false

def leftFreeColumn (v : Cap true) : Column := ⟨(2 * (v.val - 20)) % 16,Nat.mod_lt _ (by decide)⟩
def rightFreeColumn (v : Cap true) : Column := ⟨(2 * (27 - v.val)) % 16,Nat.mod_lt _ (by decide)⟩

theorem free_columns : ∀ v : Cap true, 20 ≤ v.val →
    attach true false v (leftFreeColumn v) ∧ attach true true v (rightFreeColumn v) := by
  decide +kernel

def leftExteriorParent (right : Bool) (n : ℕ) : Vertex true right n → Vertex true right n
  | .inl (.inl v) => .inr (0,leftFreeColumn v)
  | v => geometricParent true right n v

def rightExteriorParent (left : Bool) (n : ℕ) : Vertex left true n → Vertex left true n
  | .inl (.inr v) => .inr (⟨n,by omega⟩,rightFreeColumn v)
  | v => geometricParent left true n v

theorem left_parent_outside (right : Bool) (n : ℕ) (v : Vertex true right n) :
    leftExteriorParent right n v ∉ (leftOccurrence right n).cluster := by
  rcases v with (v | v) | ⟨i,c⟩
  · simp only [leftExteriorParent,left_cluster_iff,not_false_eq_true]
  · by_cases at_gate : v = gate right <;>
      simp [leftExteriorParent,geometricParent,at_gate,left_cluster_iff]
  · by_cases around : 0 < c.val <;> by_cases previous : 0 < i.val <;>
      simp [leftExteriorParent,geometricParent,around,previous,left_cluster_iff]

theorem right_parent_outside (left : Bool) (n : ℕ) (v : Vertex left true n) :
    rightExteriorParent left n v ∉ (rightOccurrence left n).cluster := by
  rcases v with (v | v) | ⟨i,c⟩
  · by_cases at_gate : v = gate left <;>
      simp [rightExteriorParent,geometricParent,at_gate,right_cluster_iff]
  · simp only [rightExteriorParent,right_cluster_iff,not_false_eq_true]
  · by_cases around : 0 < c.val <;> by_cases previous : 0 < i.val <;>
      simp [rightExteriorParent,geometricParent,around,previous,right_cluster_iff]

theorem left_exterior_descending (right : Bool) (n : ℕ) (v : Vertex true right n)
    (outside : v ∉ (leftOccurrence right n).cluster)
    (different : v ≠ geometricRoot true right n) :
    (graph true right n).Adj v (leftExteriorParent right n v) ∧
      geometricRank true right n (leftExteriorParent right n v) < geometricRank true right n v := by
  rcases v with (v | v) | ⟨i,c⟩
  · have free : 20 ≤ v.val := by
      rw [left_cluster_iff] at outside
      omega
    refine ⟨⟨rfl,(free_columns v free).1⟩,?_⟩
    change 16 * (0 : Row n).val + (leftFreeColumn v).val <
      16 * (n + 1) + 1 + capTreeRank true v
    have bound := (leftFreeColumn v).isLt
    simp only [Fin.val_zero]
    omega
  · exact geometric_descending true right n (.inl (.inr v)) different
  · exact geometric_descending true right n (.inr (i,c)) different

theorem right_exterior_descending (left : Bool) (n : ℕ) (v : Vertex left true n)
    (outside : v ∉ (rightOccurrence left n).cluster)
    (different : v ≠ geometricRoot left true n) :
    (graph left true n).Adj v (rightExteriorParent left n v) ∧
      geometricRank left true n (rightExteriorParent left n v) < geometricRank left true n v := by
  rcases v with (v | v) | ⟨i,c⟩
  · exact geometric_descending left true n (.inl (.inl v)) different
  · have free : 20 ≤ v.val := by
      rw [right_cluster_iff] at outside
      omega
    refine ⟨⟨rfl,(free_columns v free).2⟩,?_⟩
    change 16 * n + (rightFreeColumn v).val < 16 * (n + 1) + 1 + capTreeRank true v
    have bound := (rightFreeColumn v).isLt
    omega
  · exact geometric_descending left true n (.inr (i,c)) different

noncomputable section

theorem left_exterior_connected (right : Bool) (n : ℕ) :
    ((graph true right n).induce (leftOccurrence right n).clusterᶜ).Connected := by
  let root : {v : Vertex true right n // v ∉ (leftOccurrence right n).cluster} :=
    ⟨geometricRoot true right n,by rw [left_cluster_iff]; change ¬ False; trivial⟩
  let parent (v : {v : Vertex true right n // v ∉ (leftOccurrence right n).cluster}) :=
    (⟨leftExteriorParent right n v.val,left_parent_outside right n v.val⟩ :
      {v : Vertex true right n // v ∉ (leftOccurrence right n).cluster})
  apply RankedGraphConnectivity.connected _ root parent (fun v => geometricRank true right n v.val)
  intro v different
  exact left_exterior_descending right n v.val v.property
    (fun same => different (Subtype.ext same))

theorem right_exterior_connected (left : Bool) (n : ℕ) :
    ((graph left true n).induce (rightOccurrence left n).clusterᶜ).Connected := by
  let root : {v : Vertex left true n // v ∉ (rightOccurrence left n).cluster} :=
    ⟨geometricRoot left true n,by rw [right_cluster_iff]; change ¬ False; trivial⟩
  let parent (v : {v : Vertex left true n // v ∉ (rightOccurrence left n).cluster}) :=
    (⟨rightExteriorParent left n v.val,right_parent_outside left n v.val⟩ :
      {v : Vertex left true n // v ∉ (rightOccurrence left n).cluster})
  apply RankedGraphConnectivity.connected _ root parent (fun v => geometricRank left true n v.val)
  intro v different
  exact right_exterior_descending left n v.val v.property
    (fun same => different (Subtype.ext same))

end
end FourColor.ThetaCappedBand
