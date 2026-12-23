import MettapediaFourColor.LocalPortProfile

/-!
# Applying a wheel repair under upper degree bounds

The upper profile gives the strategy. The actual degrees decide
whether the prescribed seams can be contracted. The intermediate
graph used by the strategy does not enter the induction.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {n k : ℕ} [NeZero k]
namespace Row

/-- An upper profile as numbered by the finite strategy. -/
structure Numbered (L : Layout n k) : Prop where
  fits : Fits L.width k
  start : ∀ i, L.start i = (count L.width i.val : Fin k)

theorem Numbered.eq {L : Layout n k} (h : Numbered L) : shell L.width k = L := by
  obtain ⟨u,p⟩ := L
  exact congrArg (Layout.mk u) (funext fun i => (h.start i).symm)

def Under (L : Layout n k) (T : Set (Index n)) (u : Index n → ℕ) :=
  ∀ i, 0 < u i ∧ u i ≤ L.width i ∧ (i ∈ T → i+1 ∈ T → u i ≠ 1)

theorem realize {L : Layout n k} {T : Set (Index n)} {u : Index n → ℕ}
    (upper : Numbered L) (strategy : L.Solves T) (fits : Under L T u) :
    ∃ r : ℕ, ∃ _nz : NeZero r, ∃ E : Layout n r,
      E.width = u ∧ E.Ordered ∧ E.Allowed T ∧ E.Solves T := by
  let r := ∑ i, u i
  have pos : 0 < r := Finset.sum_pos (fun i _ => (fits i).1) Finset.univ_nonempty
  let _ : NeZero r := ⟨pos.ne'⟩
  have f : Fits u r := ⟨fun i => (fits i).1,rfl⟩
  refine ⟨r,inferInstance,shell u r,rfl,ordered f,fun i => (fits i).2.2,?_⟩
  have h : (shell L.width k).Solves T := by rw [upper.eq]; exact strategy
  exact solves_descend f upper.fits (fun i => (fits i).2.1) h

end Row
end
end FourColor.Augment.Local.Port.Wheel
