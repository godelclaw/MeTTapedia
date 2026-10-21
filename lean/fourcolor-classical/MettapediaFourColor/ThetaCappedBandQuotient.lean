import MettapediaFourColor.ThetaCappedBandSupply
import MettapediaFourColor.SingleClusterProjection

/-!
# Literal cap contractions close in the geometric annulus class

The projection collapses precisely the twenty-vertex cap cluster and
retains every other vertex separately. All edges of the next geometric
state have original edge lifts. Consequently the next state is the
actual simple quotient, including its complete exterior incidences.
-/

namespace FourColor.ThetaCappedBand

open SimpleGraph

set_option backward.isDefEq.respectTransparency false

def collapseCap (side : Bool) (v : Cap true) : Cap false :=
  if inside : v.val < 20 then 0
  else if side then ⟨28 - v.val,by have := v.isLt; change _ < 9; change _ < 28 at this; omega⟩
  else ⟨v.val - 19,by have := v.isLt; change _ < 9; change _ < 28 at this; omega⟩

theorem collapseCap_fibres : ∀ side : Bool, ∀ u v : Cap true,
    collapseCap side u = collapseCap side v ↔ u = v ∨ u.val < 20 ∧ v.val < 20 := by
  decide +kernel

theorem collapseCap_surjective (side : Bool) : Function.Surjective (collapseCap side) := by
  revert side
  decide +kernel

def leftProject (right : Bool) (n : ℕ) : Vertex true right n → Vertex false right n
  | .inl (.inl v) => .inl (.inl (collapseCap false v))
  | .inl (.inr v) => .inl (.inr v)
  | .inr row => .inr row

def rightProject (left : Bool) (n : ℕ) : Vertex left true n → Vertex left false n
  | .inl (.inl v) => .inl (.inl v)
  | .inl (.inr v) => .inl (.inr (collapseCap true v))
  | .inr row => .inr row

def capVertexLift (side : Bool) (v : Cap false) : Cap true :=
  if zero : v = 0 then 0
  else if side then ⟨28 - v.val,by
    have nonzero : v.val ≠ 0 := fun same => zero (Fin.ext same)
    change _ < 28
    omega⟩
  else ⟨19 + v.val,by have := v.isLt; change _ < 28; change _ < 9 at this; omega⟩

def capEdgeLift (side : Bool) (u v : Cap false) : Cap true :=
  if u = 0 then ⟨(capVertexLift side v).val - 8,by
    have bound := (capVertexLift side v).isLt
    change _ < 28 at bound ⊢
    omega⟩
  else capVertexLift side u

def capHatLift : Bool → Column → Cap true
  | false => ![12,13,13,14,14,15,15,16,16,17,17,18,18,19,19,12]
  | true => ![12,19,19,18,18,17,17,16,16,15,15,14,14,13,13,12]

def capAttachLift (side : Bool) (u : Cap false) (c : Column) : Cap true :=
  if u = 0 then capHatLift side c else capVertexLift side u

theorem cap_edge_sound : ∀ side : Bool, ∀ u v : Cap true, capAdj true u v →
    collapseCap side u = collapseCap side v ∨
      capAdj false (collapseCap side u) (collapseCap side v) := by
  decide +kernel

theorem cap_attach_sound : ∀ side : Bool, ∀ u : Cap true, ∀ c : Column,
    attach true side u c → attach false side (collapseCap side u) c := by decide +kernel

theorem cap_edge_complete : ∀ side : Bool, ∀ u v : Cap false, capAdj false u v →
    capAdj true (capEdgeLift side u v) (capEdgeLift side v u) ∧
      collapseCap side (capEdgeLift side u v) = u ∧
      collapseCap side (capEdgeLift side v u) = v := by decide +kernel

theorem cap_attach_complete : ∀ side : Bool, ∀ u : Cap false, ∀ c : Column,
    attach false side u c → attach true side (capAttachLift side u c) c ∧
      collapseCap side (capAttachLift side u c) = u := by decide +kernel

def leftLift (right : Bool) (n : ℕ) :
    Vertex false right n → Vertex false right n → Vertex true right n
  | .inl (.inl u), .inl (.inl v) => .inl (.inl (capEdgeLift false u v))
  | .inl (.inl u), .inr (_,c) => .inl (.inl (capAttachLift false u c))
  | .inl (.inl u), _ => .inl (.inl (capVertexLift false u))
  | .inl (.inr u), _ => .inl (.inr u)
  | .inr row, _ => .inr row

def rightLift (left : Bool) (n : ℕ) : Vertex left false n → Vertex left false n → Vertex left true n
  | .inl (.inr u), .inl (.inr v) => .inl (.inr (capEdgeLift true u v))
  | .inl (.inr u), .inr (_,c) => .inl (.inr (capAttachLift true u c))
  | .inl (.inr u), _ => .inl (.inr (capVertexLift true u))
  | .inl (.inl u), _ => .inl (.inl u)
  | .inr row, _ => .inr row

theorem left_sound (right : Bool) (n : ℕ) : ∀ u v : Vertex true right n,
    (graph true right n).Adj u v → leftProject right n u = leftProject right n v ∨
      (graph false right n).Adj (leftProject right n u) (leftProject right n v) := by
  rintro ((u | u) | ⟨i,c⟩) ((v | v) | ⟨j,d⟩) edge
  · rcases cap_edge_sound false u v edge with same | kept
    · exact Or.inl (congrArg (fun x => Sum.inl (Sum.inl x)) same)
    · exact Or.inr kept
  · exact edge.elim
  · exact Or.inr ⟨edge.1,cap_attach_sound false u d edge.2⟩
  · exact edge.elim
  · exact Or.inr edge
  · exact Or.inr edge
  · exact Or.inr ⟨edge.1,cap_attach_sound false v c edge.2⟩
  · exact Or.inr edge
  · exact Or.inr edge

theorem right_sound (left : Bool) (n : ℕ) : ∀ u v : Vertex left true n,
    (graph left true n).Adj u v → rightProject left n u = rightProject left n v ∨
      (graph left false n).Adj (rightProject left n u) (rightProject left n v) := by
  rintro ((u | u) | ⟨i,c⟩) ((v | v) | ⟨j,d⟩) edge
  · exact Or.inr edge
  · exact edge.elim
  · exact Or.inr edge
  · exact edge.elim
  · rcases cap_edge_sound true u v edge with same | kept
    · exact Or.inl (congrArg (fun x => Sum.inl (Sum.inr x)) same)
    · exact Or.inr kept
  · exact Or.inr ⟨edge.1,cap_attach_sound true u d edge.2⟩
  · exact Or.inr edge
  · exact Or.inr ⟨edge.1,cap_attach_sound true v c edge.2⟩
  · exact Or.inr edge

theorem left_complete (right : Bool) (n : ℕ) : ∀ u v : Vertex false right n,
    (graph false right n).Adj u v →
      (graph true right n).Adj (leftLift right n u v) (leftLift right n v u) ∧
      leftProject right n (leftLift right n u v) = u ∧
      leftProject right n (leftLift right n v u) = v := by
  rintro ((u | u) | ⟨i,c⟩) ((v | v) | ⟨j,d⟩) edge
  · have checked := cap_edge_complete false u v edge
    exact ⟨checked.1,congrArg (fun x => Sum.inl (Sum.inl x)) checked.2.1,
      congrArg (fun x => Sum.inl (Sum.inl x)) checked.2.2⟩
  · exact edge.elim
  · have checked := cap_attach_complete false u d edge.2
    exact ⟨⟨edge.1,checked.1⟩,congrArg (fun x => Sum.inl (Sum.inl x)) checked.2,rfl⟩
  · exact edge.elim
  · exact ⟨edge,rfl,rfl⟩
  · exact ⟨edge,rfl,rfl⟩
  · have checked := cap_attach_complete false v c edge.2
    exact ⟨⟨edge.1,checked.1⟩,rfl,congrArg (fun x => Sum.inl (Sum.inl x)) checked.2⟩
  · exact ⟨edge,rfl,rfl⟩
  · exact ⟨edge,rfl,rfl⟩

theorem right_complete (left : Bool) (n : ℕ) : ∀ u v : Vertex left false n,
    (graph left false n).Adj u v →
      (graph left true n).Adj (rightLift left n u v) (rightLift left n v u) ∧
      rightProject left n (rightLift left n u v) = u ∧
      rightProject left n (rightLift left n v u) = v := by
  rintro ((u | u) | ⟨i,c⟩) ((v | v) | ⟨j,d⟩) edge
  · exact ⟨edge,rfl,rfl⟩
  · exact edge.elim
  · exact ⟨edge,rfl,rfl⟩
  · exact edge.elim
  · have checked := cap_edge_complete true u v edge
    exact ⟨checked.1,congrArg (fun x => Sum.inl (Sum.inr x)) checked.2.1,
      congrArg (fun x => Sum.inl (Sum.inr x)) checked.2.2⟩
  · have checked := cap_attach_complete true u d edge.2
    exact ⟨⟨edge.1,checked.1⟩,congrArg (fun x => Sum.inl (Sum.inr x)) checked.2,rfl⟩
  · exact ⟨edge,rfl,rfl⟩
  · have checked := cap_attach_complete true v c edge.2
    exact ⟨⟨edge.1,checked.1⟩,rfl,congrArg (fun x => Sum.inl (Sum.inr x)) checked.2⟩
  · exact ⟨edge,rfl,rfl⟩

private theorem map_eq_of_lifts {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (p : V → W) (lift : W → W → V)
    (sound : ∀ u v, G.Adj u v → p u = p v ∨ H.Adj (p u) (p v))
    (complete : ∀ u v, H.Adj u v → G.Adj (lift u v) (lift v u) ∧
      p (lift u v) = u ∧ p (lift v u) = v) : G.map p = H := by
  ext u v
  constructor
  · rintro ⟨different,x,y,edge,hx,hy⟩
    rcases sound x y edge with same | kept
    · exact (different (hx.symm.trans (same.trans hy))).elim
    · simpa only [hx,hy] using kept
  · intro edge
    obtain ⟨lifted,hx,hy⟩ := complete u v edge
    exact ⟨edge.ne,lift u v,lift v u,lifted,hx,hy⟩

theorem left_map (right : Bool) (n : ℕ) :
    (graph true right n).map (leftProject right n) = graph false right n :=
  map_eq_of_lifts _ _ _ _ (left_sound right n) (left_complete right n)

theorem right_map (left : Bool) (n : ℕ) :
    (graph left true n).map (rightProject left n) = graph left false n :=
  map_eq_of_lifts _ _ _ _ (right_sound left n) (right_complete left n)

noncomputable section

theorem left_cluster_iff (right : Bool) (n : ℕ) (v : Vertex true right n) :
    v ∈ (leftOccurrence right n).cluster ↔
      match v with | .inl (.inl w) => w.val < 20 | _ => False := by
  rcases v with (v | v) | row <;>
    simp [leftOccurrence,ThetaWheelEmbedding.occurrence,ThetaWheelEmbedding.cluster,
      leftEmbedding,capOccurrence,capCluster]

theorem right_cluster_iff (left : Bool) (n : ℕ) (v : Vertex left true n) :
    v ∈ (rightOccurrence left n).cluster ↔
      match v with | .inl (.inr w) => w.val < 20 | _ => False := by
  rcases v with (v | v) | row <;>
    simp [rightOccurrence,ThetaWheelEmbedding.occurrence,ThetaWheelEmbedding.cluster,
      rightEmbedding,capOccurrence,capCluster]

theorem left_fibres (right : Bool) (n : ℕ) (u v : Vertex true right n) :
    leftProject right n u = leftProject right n v ↔
      u = v ∨ u ∈ (leftOccurrence right n).cluster ∧ v ∈ (leftOccurrence right n).cluster := by
  rcases u with (u | u) | row
  all_goals rcases v with (v | v) | other
  all_goals simp [leftProject,left_cluster_iff,collapseCap_fibres]

theorem right_fibres (left : Bool) (n : ℕ) (u v : Vertex left true n) :
    rightProject left n u = rightProject left n v ↔
      u = v ∨ u ∈ (rightOccurrence left n).cluster ∧ v ∈ (rightOccurrence left n).cluster := by
  rcases u with (u | u) | row
  all_goals rcases v with (v | v) | other
  all_goals simp [rightProject,right_cluster_iff,collapseCap_fibres]

theorem left_surjective (right : Bool) (n : ℕ) : Function.Surjective (leftProject right n) := by
  rintro ((v | v) | row)
  · obtain ⟨w,rfl⟩ := collapseCap_surjective false v
    exact ⟨.inl (.inl w),rfl⟩
  · exact ⟨.inl (.inr v),rfl⟩
  · exact ⟨.inr row,rfl⟩

theorem right_surjective (left : Bool) (n : ℕ) : Function.Surjective (rightProject left n) := by
  rintro ((v | v) | row)
  · exact ⟨.inl (.inl v),rfl⟩
  · obtain ⟨w,rfl⟩ := collapseCap_surjective true v
    exact ⟨.inl (.inr w),rfl⟩
  · exact ⟨.inr row,rfl⟩

/-- The operation supplies the next member of the same geometrically
defined class, rather than assuming that member as a repair hypothesis. -/
def leftQuotientIso (right : Bool) (n : ℕ) :
    (leftOccurrence right n).source ≃g graph false right n :=
  SingleClusterProjection.iso (leftOccurrence right n).cluster (.inl (.inl 0))
    ((left_cluster_iff right n _).mpr (by change (0 : Cap true).val < 20; decide +kernel))
    (leftProject right n) (left_fibres right n) (left_surjective right n)
    (graph true right n) (graph false right n) (left_map right n)

def rightQuotientIso (left : Bool) (n : ℕ) :
    (rightOccurrence left n).source ≃g graph left false n :=
  SingleClusterProjection.iso (rightOccurrence left n).cluster (.inl (.inr 0))
    ((right_cluster_iff left n _).mpr (by change (0 : Cap true).val < 20; decide +kernel))
    (rightProject left n) (right_fibres left n) (right_surjective left n)
    (graph left true n) (graph left false n) (right_map left n)

end

end FourColor.ThetaCappedBand
