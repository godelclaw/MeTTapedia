import MettapediaFourColor.CappedAnnulusSphere
import MettapediaFourColor.CappedAnnulusRepair
import MettapediaFourColor.SingleClusterProjection
import MettapediaFourColor.SingleClusterCarrier

/-!
# Actual connected contraction fibres in mixed annular assemblies

The cap supplies a connected cluster, its exact projection fibres and an
attachment for every remaining port. These geometric facts supply the
connected exterior and faithful planar dart carrier at either end.
The normalized simple quotient is precisely the next cap assembly.
-/

namespace FourColor.CappedAnnulus

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation ExceptionalOverlap
set_option backward.isDefEq.respectTransparency false

structure CapCluster {A B : CapData} (M : CapMap A B) where
  cluster : Set (Cap A)
  connected : (A.graph.induce cluster).Connected
  gate_inside : A.gate ∈ cluster
  fibres : ∀ side u v, M.value side u = M.value side v ↔
    u = v ∨ u ∈ cluster ∧ v ∈ cluster
  outsideColumn : Bool → Cap A → Column
  outsideAttached : ∀ side v, v ∉ cluster → attach A side v (outsideColumn side v)

noncomputable section

namespace CapCluster

variable {A B : CapData} {M : CapMap A B} (S : CapCluster M)

def leftCluster (right : CapData) (n : ℕ) : Set (Vertex A right n) :=
  leftActive S.cluster right n
def rightCluster (left : CapData) (n : ℕ) : Set (Vertex left A n) :=
  rightActive S.cluster left n

theorem left_cluster_connected (right : CapData) (n : ℕ) :
    ((graph A right n).induce (S.leftCluster right n)).Connected := by
  let f : A.graph.induce S.cluster →g (graph A right n).induce (S.leftCluster right n) := {
    toFun := fun v => ⟨.inl (.inl v.val),v.property⟩
    map_rel' := fun edge => edge }
  apply S.connected.map f
  rintro ⟨v,h⟩
  rcases v with (v | v) | row
  · exact ⟨⟨v,h⟩,rfl⟩
  · exact h.elim
  · exact h.elim

theorem right_cluster_connected (left : CapData) (n : ℕ) :
    ((graph left A n).induce (S.rightCluster left n)).Connected := by
  let f : A.graph.induce S.cluster →g (graph left A n).induce (S.rightCluster left n) := {
    toFun := fun v => ⟨.inl (.inr v.val),v.property⟩
    map_rel' := fun edge => edge }
  apply S.connected.map f
  rintro ⟨v,h⟩
  rcases v with (v | v) | row
  · exact h.elim
  · exact ⟨⟨v,h⟩,rfl⟩
  · exact h.elim

def leftExteriorParent (right : CapData) (n : ℕ) : Vertex A right n → Vertex A right n
  | .inl (.inl v) => .inr (0,S.outsideColumn false v)
  | v => geometricParent A right n v

def rightExteriorParent (left : CapData) (n : ℕ) : Vertex left A n → Vertex left A n
  | .inl (.inr v) => .inr (⟨n,by omega⟩,S.outsideColumn true v)
  | v => geometricParent left A n v

theorem left_parent_outside (right : CapData) (n : ℕ) (v : Vertex A right n) :
    S.leftExteriorParent right n v ∉ S.leftCluster right n := by
  rcases v with (v | v) | ⟨i,c⟩
  · change ¬ False; trivial
  · by_cases at_gate : v = gate right <;>
      simp [leftExteriorParent,geometricParent,at_gate,leftCluster]
  · by_cases around : 0 < c.val <;> by_cases previous : 0 < i.val <;>
      simp [leftExteriorParent,geometricParent,around,previous,leftCluster]

theorem right_parent_outside (left : CapData) (n : ℕ) (v : Vertex left A n) :
    S.rightExteriorParent left n v ∉ S.rightCluster left n := by
  rcases v with (v | v) | ⟨i,c⟩
  · by_cases at_gate : v = gate left <;>
      simp [rightExteriorParent,geometricParent,at_gate,rightCluster]
  · change ¬ False; trivial
  · by_cases around : 0 < c.val <;> by_cases previous : 0 < i.val <;>
      simp [rightExteriorParent,geometricParent,around,previous,rightCluster]

theorem left_exterior_descending (right : CapData) (n : ℕ) (v : Vertex A right n)
    (outside : v ∉ S.leftCluster right n) (different : v ≠ geometricRoot A right n) :
    (graph A right n).Adj v (S.leftExteriorParent right n v) ∧
      geometricRank A right n (S.leftExteriorParent right n v) < geometricRank A right n v := by
  rcases v with (v | v) | ⟨i,c⟩
  · refine ⟨⟨rfl,S.outsideAttached false v outside⟩,?_⟩
    change 16 * (0 : Row n).val + (S.outsideColumn false v).val <
      16 * (n + 1) + 1 + capTreeRank A v
    have bound := (S.outsideColumn false v).isLt
    simp only [Fin.val_zero]
    omega
  · exact geometric_descending A right n (.inl (.inr v)) different
  · exact geometric_descending A right n (.inr (i,c)) different

theorem right_exterior_descending (left : CapData) (n : ℕ) (v : Vertex left A n)
    (outside : v ∉ S.rightCluster left n) (different : v ≠ geometricRoot left A n) :
    (graph left A n).Adj v (S.rightExteriorParent left n v) ∧
      geometricRank left A n (S.rightExteriorParent left n v) < geometricRank left A n v := by
  rcases v with (v | v) | ⟨i,c⟩
  · exact geometric_descending left A n (.inl (.inl v)) different
  · refine ⟨⟨rfl,S.outsideAttached true v outside⟩,?_⟩
    change 16 * n + (S.outsideColumn true v).val < 16 * (n + 1) + 1 + capTreeRank A v
    have bound := (S.outsideColumn true v).isLt
    omega
  · exact geometric_descending left A n (.inr (i,c)) different

theorem left_exterior_connected (right : CapData) (n : ℕ) :
    ((graph A right n).induce (S.leftCluster right n)ᶜ).Connected := by
  let root : {v : Vertex A right n // v ∉ S.leftCluster right n} :=
    ⟨geometricRoot A right n,by change ¬ False; trivial⟩
  let parent (v : {v : Vertex A right n // v ∉ S.leftCluster right n}) :=
    (⟨S.leftExteriorParent right n v.val,S.left_parent_outside right n v.val⟩ :
      {v : Vertex A right n // v ∉ S.leftCluster right n})
  apply RankedGraphConnectivity.connected _ root parent (fun v => geometricRank A right n v.val)
  intro v different
  exact S.left_exterior_descending right n v.val v.property
    (fun same => different (Subtype.ext same))

theorem right_exterior_connected (left : CapData) (n : ℕ) :
    ((graph left A n).induce (S.rightCluster left n)ᶜ).Connected := by
  let root : {v : Vertex left A n // v ∉ S.rightCluster left n} :=
    ⟨geometricRoot left A n,by change ¬ False; trivial⟩
  let parent (v : {v : Vertex left A n // v ∉ S.rightCluster left n}) :=
    (⟨S.rightExteriorParent left n v.val,S.right_parent_outside left n v.val⟩ :
      {v : Vertex left A n // v ∉ S.rightCluster left n})
  apply RankedGraphConnectivity.connected _ root parent (fun v => geometricRank left A n v.val)
  intro v different
  exact S.right_exterior_descending left n v.val v.property
    (fun same => different (Subtype.ext same))

theorem left_fibres (right : CapData) (n : ℕ) (u v : Vertex A right n) :
    leftProject M right n u = leftProject M right n v ↔
      u = v ∨ u ∈ S.leftCluster right n ∧ v ∈ S.leftCluster right n := by
  rcases u with (u | u) | row
  all_goals rcases v with (v | v) | other
  all_goals simp [leftProject,leftCluster,S.fibres]

theorem right_fibres (left : CapData) (n : ℕ) (u v : Vertex left A n) :
    rightProject M left n u = rightProject M left n v ↔
      u = v ∨ u ∈ S.rightCluster left n ∧ v ∈ S.rightCluster left n := by
  rcases u with (u | u) | row
  all_goals rcases v with (v | v) | other
  all_goals simp [rightProject,rightCluster,S.fibres]

def leftQuotientIso (right : CapData) (n : ℕ) :
    SingleClusterQuotient.source (S.leftCluster right n) (graph A right n) ≃g graph B right n :=
  SingleClusterProjection.iso (S.leftCluster right n) (.inl (.inl A.gate)) S.gate_inside
    (leftProject M right n) (S.left_fibres right n) (left_surjective M right n)
    _ _ (left_map M right n)

def rightQuotientIso (left : CapData) (n : ℕ) :
    SingleClusterQuotient.source (S.rightCluster left n) (graph left A n) ≃g graph left B n :=
  SingleClusterProjection.iso (S.rightCluster left n) (.inl (.inr A.gate)) S.gate_inside
    (rightProject M left n) (S.right_fibres left n) (right_surjective M left n)
    _ _ (right_map M left n)

theorem left_quotient_observation (right : CapData) (n : ℕ) (v : Vertex A right n) :
    S.leftQuotientIso right n (SingleClusterQuotient.quotient (S.leftCluster right n) v) =
      leftProject M right n v :=
  SingleClusterProjection.value_quotient (S.leftCluster right n) (.inl (.inl A.gate))
    S.gate_inside (leftProject M right n) (S.left_fibres right n) v

theorem right_quotient_observation (left : CapData) (n : ℕ) (v : Vertex left A n) :
    S.rightQuotientIso left n (SingleClusterQuotient.quotient (S.rightCluster left n) v) =
      rightProject M left n v :=
  SingleClusterProjection.value_quotient (S.rightCluster left n) (.inl (.inr A.gate))
    S.gate_inside (rightProject M left n) (S.right_fibres left n) v

theorem left_crosses (right : CapData) (n : ℕ) :
    ∃ v ∈ S.leftCluster right n, ∃ w ∉ S.leftCluster right n, (graph A right n).Adj v w :=
  ⟨.inl (.inl A.gate),S.gate_inside,.inr (0,0),by change ¬ False; trivial,
    ⟨rfl,A.gateAttached false⟩⟩

theorem right_crosses (left : CapData) (n : ℕ) :
    ∃ v ∈ S.rightCluster left n, ∃ w ∉ S.rightCluster left n, (graph left A n).Adj v w :=
  ⟨.inl (.inr A.gate),S.gate_inside,.inr (⟨n,by omega⟩,0),by change ¬ False; trivial,
    ⟨rfl,A.gateAttached true⟩⟩

theorem left_planar (right : CapData) (n : ℕ) :
    (SingleClusterCarrier.carrier (rotation A right n) (triangular A right n)
      (S.leftCluster right n)).Planar ∧
    ∀ a b : SingleClusterCarrier.Dart (G := graph A right n) (S.leftCluster right n),
      (SingleClusterCarrier.carrier (rotation A right n) (triangular A right n)
        (S.leftCluster right n)).CNode a b ↔
        SingleClusterCarrier.Q (S.leftCluster right n) a.val.fst =
          SingleClusterCarrier.Q (S.leftCluster right n) b.val.fst :=
  SingleClusterCarrier.planar_and_faithful (rotation A right n) (triangular A right n)
    (sphere A right n) (S.leftCluster right n) (S.left_cluster_connected right n)
    (S.left_exterior_connected right n) (S.left_crosses right n)

theorem right_planar (left : CapData) (n : ℕ) :
    (SingleClusterCarrier.carrier (rotation left A n) (triangular left A n)
      (S.rightCluster left n)).Planar ∧
    ∀ a b : SingleClusterCarrier.Dart (G := graph left A n) (S.rightCluster left n),
      (SingleClusterCarrier.carrier (rotation left A n) (triangular left A n)
        (S.rightCluster left n)).CNode a b ↔
        SingleClusterCarrier.Q (S.rightCluster left n) a.val.fst =
          SingleClusterCarrier.Q (S.rightCluster left n) b.val.fst :=
  SingleClusterCarrier.planar_and_faithful (rotation left A n) (triangular left A n)
    (sphere left A n) (S.rightCluster left n) (S.right_cluster_connected left n)
    (S.right_exterior_connected left n) (S.right_crosses left n)

end CapCluster
end
end FourColor.CappedAnnulus
