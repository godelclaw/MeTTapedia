import MettapediaFourColor.CappedAnnulusHalfFaces
import MettapediaFourColor.FiniteStarRotation

/-!
# A spherical mesh with six independently fillable holes

The mesh lists only its own vertices and incidences. Each boundary vertex
belongs to exactly one ordered sixteen-cycle. Two consecutive positions in
its cyclic star are reserved for the boundary pair of the inserted disk.
The disk geometry and the mesh geometry are certified independently.
-/

namespace FourColor.PortedSphereData

open SimpleGraph AnnularCapData
set_option backward.isDefEq.respectTransparency false

abbrev Port := Fin 6

structure Raw where
  size : ℕ
  inner : Fin size → List (Fin size)
  hole : Fin size → Option (Port × Column)
  ring : Port → Column → Fin size
  root : Fin size
  parent : Fin size → Fin size
  rank : Fin size → ℕ
  rankBound : ℕ

abbrev Core (M : Raw) := Fin M.size
abbrev Mark (M : Raw) := Bool ⊕ Core M

def localStar (M : Raw) (u : Core M) : List (Mark M) :=
  (if (M.hole u).isSome then [.inl false,.inl true] else []) ++ (M.inner u).map Sum.inr

def next (M : Raw) (u : Core M) (v : Mark M) : Mark M := (localStar M u).formPerm v
def location (M : Raw) (u : Core M) : Port × Column := (M.hole u).getD (0,0)

def faceCheck (M : Raw) (u v : Core M) : Prop :=
  match next M v (.inr u) with
  | .inl false => (M.hole v).isSome ∧
      u = M.ring (location M v).1 ((location M v).2+1)
  | .inl true => False
  | .inr w => next M w (.inr v) = .inr u ∧ next M u (.inr w) = .inr v

instance (M : Raw) (u v : Core M) : Decidable (faceCheck M u v) := by
  unfold faceCheck
  split <;> infer_instance

structure Certified extends Raw where
  innerNodup : ∀ u, (inner u).Nodup
  innerSymm : ∀ u v, v ∈ inner u → u ∈ inner v
  innerIrrefl : ∀ u, u ∉ inner u
  ringHole : ∀ p c, hole (ring p c) = some (p,c)
  holeRing : ∀ u p c, hole u = some (p,c) → u = ring p c
  boundaryNext : ∀ p c,
    next toRaw (ring p c) (.inl false) = .inl true ∧
    next toRaw (ring p c) (.inl true) = .inr (ring p (c+15)) ∧
    next toRaw (ring p c) (.inr (ring p (c+1))) = .inl false
  boundaryEdges : ∀ p c, ring p (c+15) ∈ inner (ring p c) ∧
    ring p (c+1) ∈ inner (ring p c)
  faces : ∀ u, (inner u).all (fun v => decide (faceCheck toRaw u v)) = true
  tree : ∀ u, u ≠ root → parent u ∈ inner u ∧ rank (parent u) < rank u
  rankSmall : ∀ u, rank u ≤ rankBound
  balance : (∑ u, (localStar toRaw u).length) + 12 = 6*size + 36

instance (M : Certified) : NeZero M.size := ⟨by have h := M.root.isLt; omega⟩

variable (M : Certified)

theorem ring_injective : Function.Injective (fun pc : Port × Column => M.ring pc.1 pc.2) := by
  intro a b same
  have h := congrArg M.hole same
  simpa only [M.ringHole,Option.some.injEq] using h

theorem location_ring (p : Port) (c : Column) : location M.toRaw (M.ring p c) = (p,c) := by
  simp only [location,M.ringHole,Option.getD_some]

theorem local_nodup (u : Core M.toRaw) : (localStar M.toRaw u).Nodup := by
  have mapped : ((M.inner u).map (Sum.inr : Core M.toRaw → Mark M.toRaw)).Nodup :=
    (M.innerNodup u).map Sum.inr_injective
  unfold localStar
  split <;> simpa using mapped

theorem local_core (u v : Core M.toRaw) : .inr v ∈ localStar M.toRaw u ↔ v ∈ M.inner u := by
  unfold localStar
  split <;> simp

theorem local_mark (u : Core M.toRaw) (b : Bool) :
    .inl b ∈ localStar M.toRaw u ↔ (M.hole u).isSome := by
  unfold localStar
  cases b <;> split <;> simp_all

abbrev Caps (T : Port → AnnularCapData.Certified) := (p : Port) × Fin (T p).size

end FourColor.PortedSphereData
