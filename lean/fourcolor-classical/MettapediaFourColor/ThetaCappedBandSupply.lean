import MettapediaFourColor.ThetaCappedBand
import MettapediaFourColor.ThetaWheelEmbedding

/-!
# Independently supplied coupled caps at every annular length

The fixed cap contains an induced theta and its entire active stars.
Attaching any of the four end-state combinations to an arbitrary number
of rows therefore supplies actual occurrences at every full end. Neither
a colouring nor a successful reduction history is used for recognition.
-/

namespace FourColor.ThetaCappedBand

open SimpleGraph

noncomputable section

def fullCapGraph : SimpleGraph (Cap true) where
  Adj := capAdj true
  symm := ⟨cap_symm true⟩
  loopless := ⟨cap_loopless true⟩

instance : DecidableRel fullCapGraph.Adj := inferInstanceAs (DecidableRel (capAdj true))

abbrev Index := ThetaWheelListRepair.Vertex 2 4

def capPetal : Index → Cap true
  | .inl false => 0
  | .inl true => 1
  | .inr (.inl i) => ![6,5,4] i
  | .inr (.inr i) => ![7,8,9,10,11] i

def capPetalEmbedding : ThetaWheelListRepair.graph 2 4 ↪g fullCapGraph where
  toFun := capPetal
  inj' := by decide +kernel
  map_rel_iff' := by decide +kernel

def capCluster : Set (Cap true) := {v | v.val < 20}

instance : DecidablePred (· ∈ capCluster) := fun v => inferInstanceAs (Decidable (v.val < 20))

def capParent : Cap true → Cap true :=
  ![0,0,0,0,1,2,0,0,3,3,3,1,1,4,6,0,7,8,9,11,0,0,0,0,0,0,0,0]

def capRank : Cap true → ℕ :=
  ![0,1,1,1,2,2,1,1,2,2,2,2,2,3,2,1,2,3,3,3,0,0,0,0,0,0,0,0]

theorem cap_parents : ∀ v : Cap true, v ∈ capCluster → capParent v ∈ capCluster ∧
    (v ≠ 0 → fullCapGraph.Adj v (capParent v) ∧ capRank (capParent v) < capRank v) := by
  decide +kernel

theorem cap_cluster_connected : (fullCapGraph.induce capCluster).Connected := by
  let root : capCluster := ⟨0,by decide +kernel⟩
  let parent (v : capCluster) : capCluster := ⟨capParent v.val,(cap_parents v.val v.property).1⟩
  apply RankedGraphConnectivity.connected _ root parent (fun v => capRank v.val)
  intro v different
  exact (cap_parents v.val v.property).2 (fun same => different (Subtype.ext same))

def capOccurrence : ThetaWheelOccurrence.Data fullCapGraph where
  p := 2
  q := 4
  petal := capPetalEmbedding
  cluster := capCluster
  active_inside := by decide +kernel
  cluster_connected := cap_cluster_connected
  rigid_independent := by decide +kernel
  upper_free := ![22,21,20]
  lower_free := ![23,24,25,26,27]
  upper_free_outside := by decide +kernel
  lower_free_outside := by decide +kernel
  upper_free_adj := by decide +kernel
  lower_free_adj := by decide +kernel
  junction_ports := by decide +kernel
  upper_ports := by decide +kernel
  lower_ports := by decide +kernel

theorem active_not_attached : ∀ side : Bool, ∀ i : Index, ∀ c : Column,
    ¬ attach true side (capPetal i) c := by decide +kernel

def leftEmbedding (right : Bool) (n : ℕ) : fullCapGraph ↪g graph true right n where
  toFun v := .inl (.inl v)
  inj' := fun _ _ h => Sum.inl.inj (Sum.inl.inj h)
  map_rel_iff' := Iff.rfl

def rightEmbedding (left : Bool) (n : ℕ) : fullCapGraph ↪g graph left true n where
  toFun v := .inl (.inr v)
  inj' := fun _ _ h => Sum.inr.inj (Sum.inl.inj h)
  map_rel_iff' := Iff.rfl

theorem left_active_complete (right : Bool) (n : ℕ) (i : Index)
    (w : Vertex true right n) (edge : (graph true right n).Adj
      (leftEmbedding right n (capOccurrence.petal i)) w) :
    ∃ v, leftEmbedding right n v = w := by
  rcases w with (v | v) | ⟨j,c⟩
  · exact ⟨v,rfl⟩
  · exact edge.elim
  · exact (active_not_attached false i c edge.2).elim

theorem right_active_complete (left : Bool) (n : ℕ) (i : Index)
    (w : Vertex left true n) (edge : (graph left true n).Adj
      (rightEmbedding left n (capOccurrence.petal i)) w) :
    ∃ v, rightEmbedding left n v = w := by
  rcases w with (v | v) | ⟨j,c⟩
  · exact edge.elim
  · exact ⟨v,rfl⟩
  · exact (active_not_attached true i c edge.2).elim

def leftOccurrence (right : Bool) (n : ℕ) : ThetaWheelOccurrence.Data (graph true right n) :=
  ThetaWheelEmbedding.occurrence capOccurrence (leftEmbedding right n)
    (left_active_complete right n)

def rightOccurrence (left : Bool) (n : ℕ) : ThetaWheelOccurrence.Data (graph left true n) :=
  ThetaWheelEmbedding.occurrence capOccurrence (rightEmbedding left n)
    (right_active_complete left n)

/-- A full end always supplies an interacting reduction, regardless of
the length or the state of the other end. -/
theorem supplied (left right : Bool) (n : ℕ) (nonterminal : left = true ∨ right = true) :
    Nonempty (ThetaWheelOccurrence.Data (graph left right n)) := by
  rcases nonterminal with rfl | rfl
  · exact ⟨leftOccurrence right n⟩
  · exact ⟨rightOccurrence left n⟩

end
end FourColor.ThetaCappedBand
