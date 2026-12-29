import MettapediaFourColor.LocalPortMomentRim
import MettapediaFourColor.LocalPortPlateContract

/-!
# Using the same two known stars to grow a disk
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Plate
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Moment
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable (P : Plate)

/-- All centres are already located. A vertex of the boundary is
fixed as soon as one of the recorded rows passes through it. -/
def fixed (s : List P.Cell) (j : P.Label) :=
  (∃ i, P.base i = j) ∨ ∃ i ∈ s, P.AtCell i j

/-- A triangular face read at either of the two previous centres. -/
def given (s : List P.Cell) (c : P.Cell) (i j : P.Label) :=
  ∃ d ∈ s, (P.base d = i ∧ P.Step d j (P.base c)) ∨
    (P.base d = j ∧ P.Step d (P.base c) i)

def builds (s : List P.Cell) (c : P.Cell) :=
  (∀ i j, P.tip c i = P.tip c j → i = j) ∧
  (∀ i : Fin (P.count c), i.val = 0 →
    P.given s c (P.tip c i) (P.tip c (P.succ c i))) ∧
  ∀ i : Fin (P.count c), i.val + 1 < P.count c →
    P.fixed s (P.tip c (P.succ c i)) →
      P.given s c (P.tip c i) (P.tip c (P.succ c i))

instance (s) (j) : Decidable (P.fixed s j) := by unfold fixed; infer_instance
instance (s) (c) (i j) : Decidable (P.given s c i j) := by unfold given; infer_instance
instance (s) (c) : Decidable (P.builds s c) := by unfold builds; infer_instance

def grows (s : List P.Cell) : List P.Cell → Bool
  | [] => (List.finRange P.n).all fun i => decide (i ∈ s)
  | c :: q => decide (P.builds s c) && grows (c :: s) q

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}

structure Outline (R : Data G) (s : List P.Cell) (z : P.Label → W) : Prop where
  size : ∀ c, G.degree (z (P.base c)) = P.count c
  turn : ∀ c ∈ s, ∀ i, Corner R (z (P.base c)) (z (P.tip c i)) (z (P.tip c (P.succ c i)))

variable {P} {z : P.Label → W} {s : List P.Cell} {c : P.Cell} {i j : P.Label}

omit [G.LocallyFinite] in
theorem given_start (face : P.given s c i j) : P.fixed s i := by
  obtain ⟨d,h,(⟨rfl,_⟩|⟨_,u,f,rfl⟩)⟩ := face
  · exact .inl ⟨_,rfl⟩
  exact .inr ⟨_,h,_,rfl⟩

theorem Outline.corner (a : P.Outline R s z) (tri : Triangular R)
    (face : P.given s c i j) : Corner R (z (P.base c)) (z i) (z j) := by
  obtain ⟨d,h,(⟨rfl,u,rfl,b⟩|⟨rfl,u,b,rfl⟩)⟩ := face
  · have t := a.turn _ h u
    rw [b] at t
    exact (t.rotate R tri).rotate R tri
  have t := a.turn _ h u
  rw [b] at t
  exact t.rotate R tri

theorem successor (i : Fin (P.count c)) [NeZero (P.count c)] :
    P.succ c i = (i + 1 : Fin (P.count c)) := by
  apply Fin.ext
  simp [succ,WheelNeighborhood.next, Fin.val_add]

omit [G.LocallyFinite] in
theorem pinned {k : ℕ} [NeZero k] {u v : Fin k → W} {x : W}
    (t : ∀ i, Corner R x (u i) (u (i + 1))) (f : Fin k → Prop)
    (zero : u 0 = v 0)
    (step : ∀ i : Fin k, i.val + 1 < k → f (i + 1) →
      f i ∧ Corner R x (v i) (v (i + 1))) :
    ∀ i, f i → u i = v i := by
  intro i
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    induction i using Fin.induction with
    | zero => exact fun _ => zero
    | succ i ih =>
      rw [← Fin.coeSucc_eq_succ]
      intro h
      obtain ⟨old,corner⟩ := step i.castSucc (by simp) h
      rw [← ih old] at corner
      exact corner_right_unique (t _) corner

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Plate
