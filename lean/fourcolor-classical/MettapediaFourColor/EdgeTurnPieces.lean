import MettapediaFourColor.EdgeTurnCircuit

/-!
# One bit per shared edge across any partition of the vertices
-/
namespace FourColor.EdgeTurn
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24StellarDualStructure EulerianSphere
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (geo : Geometry R)

open GoertzelV24FaceDualConnectedness

variable {I : Type*} (part : V → I)

def owner (d : R.D) := part (R.vertOf d)

/-- A piece satisfies the six-state tests and agrees at each
internal edge. There is no requirement on the far side of the seam. -/
def Inside (i : I) (x : R.D → F2) :=
  ∀ d, owner R part d = i →
    run (word R x d) = 0 ∧ (owner R part (R.alpha d) = i → x d = x (R.alpha d))

def Sew (p : I → R.D → F2) (d : R.D) := p (owner R part d) d

/-- Only boundary darts occur in this test. -/
def Match (p : I → R.D → F2) :=
  ∀ d, owner R part d ≠ owner R part (R.alpha d) →
    Sew R part p d = Sew R part p (R.alpha d)

theorem at_owner (p : I → R.D → F2) (d : R.D) :
    word R (Sew R part p) d = word R (p (owner R part d)) d := by
  simp only [word,Sew,owner,origin]

include geo in
theorem compatible (p : I → R.D → F2) :
    Local R (Sew R part p) ↔ (∀ i, Inside R part i (p i)) ∧ Match R part p := by
  rw [passes R geo]
  constructor
  · rintro ⟨eq,h⟩
    refine ⟨?_,fun d _ => (eq d).symm⟩
    rintro _ d rfl
    refine ⟨by rw [← at_owner]; exact h d,fun e => ?_⟩
    simpa only [Sew,e] using (eq d).symm
  rintro ⟨inside,onEdge⟩
  refine ⟨?_,fun d => ?_⟩
  · intro d
    by_cases h : owner R part d = owner R part (R.alpha d)
    · simpa only [Sew,← h] using ((inside _ d rfl).2 h.symm).symm
    · exact (onEdge d h).symm
  · rw [at_owner]
    exact (inside _ d rfl).1

include geo
variable (simple : Function.Injective R.endpoints)
include simple

/-- Any number of pieces and any topology of their contacts.
The same field on each piece must be used at all its contacts. -/
theorem stitch (p : I → R.D → F2) :
    (∃ C : (rotationPrimalGraph R).Coloring Color, Displays R C (Sew R part p)) ↔
      (∀ i, Inside R part i (p i)) ∧ Match R part p :=
  (local_iff R geo simple).symm.trans (compatible R geo part p)

theorem stitch_count (p : I → R.D → F2)
    (h : ∀ i, Inside R part i (p i)) (fit : Match R part p) :
    Nat.card {C : (rotationPrimalGraph R).Coloring Color // Displays R C (Sew R part p)} = 24 :=
  witnesses R geo simple ((compatible R geo part p).mpr ⟨h,fit⟩)

/-- The existential interface of one piece, projected to the
cut edges. Internal bits can be chosen independently across pieces. -/
def Allows (i : I) (b : E → F2) :=
  ∃ x, Inside R part i x ∧ ∀ d, owner R part d = i →
    owner R part (R.alpha d) ≠ i → x d = b (R.edgeOf d)

def Shows (b : E → F2) (C : (rotationPrimalGraph R).Coloring Color) :=
  ∀ d, owner R part d ≠ owner R part (R.alpha d) →
    (b (R.edgeOf d) = 1 ↔ C (tip R d) = C (tip R (R.alpha d)))

def meaning (C : V → Color) (d : R.D) : F2 :=
  if C (tip R d) = C (tip R (R.alpha d)) then 1 else 0

omit geo simple in
theorem denotes (C : V → Color) : Displays R C (meaning R C) := by
  simp [Displays,meaning]

/-- Every solution of the reduced problem lifts, with the exact
boundary observation prescribed at every cut edge. -/
theorem eliminate (b : E → F2) :
    (∀ i, Allows R part i b) ↔ ∃ C, Shows R part b C := by
  constructor
  · intro h
    choose p ok val using h
    have readAt (d) (hd : owner R part d ≠ owner R part (R.alpha d)) :
        Sew R part p d = b (R.edgeOf d) := val _ _ rfl hd.symm
    have agree : Match R part p := by
      intro d hd
      rw [readAt d hd,readAt _ (by rw [R.alpha_involutive]; exact hd.symm),R.edge_alpha]
    obtain ⟨C,c⟩ := (stitch R geo part simple p).mpr ⟨ok,agree⟩
    exact ⟨C,fun d hd => by rw [← readAt d hd]; exact c d⟩
  · rintro ⟨C,h⟩ i
    have ok := ((stitch R geo part simple (fun _ => meaning R C)).mp
      ⟨C,denotes R C⟩).1 i
    refine ⟨_,ok,?_⟩
    rintro d rfl hd
    exact (by decide : ∀ u v : F2, (u = 1 ↔ v = 1) → u = v) _ _
      ((denotes R C d).trans (h d hd.symm).symm)


end
end FourColor.EdgeTurn
