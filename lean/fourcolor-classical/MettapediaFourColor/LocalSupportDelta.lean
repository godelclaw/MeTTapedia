import MettapediaFourColor.LocalSupportNormal

/-!
# The difference field remembers the two return systems
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Support
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

attribute [local instance] Classical.propDecidable
open Region.Cut
variable {V : Type} {G F H M : SimpleGraph V} {S : V → Prop} {i j : V}

variable {d u w : Sym2 V → Ink}

/-- A value of 11 means both systems use the edge. -/
structure Delta (G F H : SimpleGraph V) (w : Sym2 V → Ink) : Prop where
  closed : Boundary G w 0
  joint : ∀ ⦃i j⦄, F.Adj i j → H.Adj i j → w s(i, j) = (1, 1)
  gap : ∀ ⦃i j⦄, (G \ (F ⊔ H)).Adj i j → w s(i, j) ≠ (1, 1)

theorem Delta.decode (p : Delta G F H w) : Joint G F H (firstBit w) (secondBit w) := by
  have binary (v : F2) : Bit (1, 0) (v, 0) :=
    (show ∀ v : F2, Bit (1, 0) (v, 0) by unfold Bit; decide +kernel) v
  refine ⟨⟨first_flow p.closed,fun _ _ _ => binary _,?_⟩,
    ⟨second_flow p.closed,fun _ _ _ => binary _,?_⟩,?_⟩
  · intro i j f h
    simp [firstBit,p.joint f h]
  · intro i j f h
    simp [secondBit,p.joint f h]
  intro i j e
  exact (show ∀ v : Ink, v ≠ (1, 1) → (v.1, 0) = (0 : Ink) ∨ (v.2, 0) = (0 : Ink)
    by decide +kernel) _ (p.gap e)

theorem Joint.pack (p : Joint G F H d u) : Delta G F H (d + flip u) := by
  refine ⟨by simpa only [zero_add] using p.a.closed.add (flip_boundary p.b.closed),?_,?_⟩
  · intro i j f h
    simp only [Pi.add_apply,flip,p.a.onMark f h,p.b.onMark f h]
    decide
  intro i j e
  rw [Pi.add_apply,flip]
  rcases p.outside e with h|h
  · rcases p.b.bit e.1 with k|k <;> rw [h,k] <;> decide
  rcases p.a.bit e.1 with k|k <;> rw [h,k] <;> decide

theorem Joint.overlap (p : Joint G F H d u) (e : G.Adj i j) :
    (d + flip u) s(i, j) = (1, 1) ↔ d s(i, j) ≠ 0 ∧ u s(i, j) ≠ 0 := by
  rw [Pi.add_apply,flip]
  rcases p.a.bit e with l|l <;> rcases p.b.bit e with r|r <;> rw [l,r] <;> decide

variable [Fintype V] [DecidableRel G.Adj] {a : V → Ink}

theorem Delta.shift (g : Geometry G) (m : Local.Full G F) (n : Local.Full G H)
    (p : Delta G F H w) (s : Shift (F ⊔ H) a) :
    Delta G F H (w + put (F ⊔ H) a) ∧ Agrees G (F ⊔ H) w (w + put (F ⊔ H) a) := by
  obtain ⟨b,r⟩ := (pair_thin g m n).place g s
  have t : Agrees G (F ⊔ H) w (w + put (F ⊔ H) a) := by
    intro i j e u
    rw [Pi.add_apply,r ⟨e,u⟩,add_zero]
  refine ⟨⟨by simpa only [zero_add] using p.closed.add b,?_,?_⟩,t⟩
  · intro i j f h
    rw [Pi.add_apply,put_at s.1,ite_eq_left (show (F ⊔ H).Adj i j from .inl f),
      s.2 _ ((tip_iff m n).mpr ⟨_,f,h⟩),add_zero]
    exact p.joint f h
  intro i j e
  rw [t e.1 e.2]
  exact p.gap e

theorem Delta.trial (g : Geometry G) (m : Local.Full G F) (n : Local.Full G H)
    (p : Delta G F H w) : Trial G F H (duet F H + w) := by
  simpa only [paint,both_bits] using p.decode.trial g m n

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Support
