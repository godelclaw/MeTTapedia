import MettapediaFourColor.LocalSupportCheapest

/-!
# The exact price test for a fixed complete witness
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

variable [Fintype V] [DecidableRel G.Adj] {z : Sym2 V → Ink} {x y : V}

theorem calibrated (g : Geometry G) (p : Partner G F H x y) (s : Sound G z)
    (fr : z s(x, y) = (1, 1)) : Compatible G F H (duet F H + z) z := by
  obtain ⟨d,u,jnt,eq⟩ := encode g p s fr
  have inv : duet F H + (duet F H + z) = z := by
    have e : duet F H + duet F H = 0 := funext fun _ => ink_twice _
    rw [← add_assoc,e,zero_add]
  have k : d + flip u = duet F H + z := by
    rw [← eq,paint,← add_assoc,show duet F H + duet F H = 0 from funext fun _ =>
      ink_twice _,zero_add]
  refine ⟨k ▸ jnt.pack,s,?_⟩
  rw [inv]
  exact fun _ _ _ _ => rfl

/-- The budget can depend on the component. We count each undirected
edge once even when both its ends lie on the circuit. -/
theorem budget (g : Geometry G) (p : Partner G F H x y) (s : Sound G z)
    (fr : z s(x, y) = (1, 1)) (b : V → ℕ) :
    (∃ d u, Joint G F H d u ∧ Agrees G (F ⊔ H) (paint F H d u) z ∧
      ∀ i, ¬mark F H i → frequency (F ⊔ H) (d + flip u) i (1, 1) ≤ b i) ↔
    ∀ i, ¬mark F H i → ∃ c, frequency (F ⊔ H) (duet F H + z) i c ≤ b i := by
  have t := calibrated g p s fr
  constructor
  · rintro ⟨d,u,jnt,eq,bound⟩ i r
    have h : Compatible G F H (d + flip u) z := ⟨jnt.pack,s,eq⟩
    obtain ⟨a,_,same⟩ := frequency_orbit g (pair_thin g p.first p.second)
      t.1.closed h.1.closed (t.same h)
    exact ⟨_,(same i (1, 1)).symm.le.trans (bound i r)⟩
  intro allowed
  obtain ⟨v,h,low,_⟩ := t.optimal g p.first p.second
  refine ⟨_,_,h.1.decode,?_,?_⟩
  · simpa only [paint,both_bits] using h.2.2
  intro i no
  rw [both_bits]
  obtain ⟨c,k⟩ := allowed i no
  exact (low i no c).trans k

theorem separate (g : Geometry G) (p : Partner G F H x y) (s : Sound G z)
    (fr : z s(x, y) = (1, 1)) :
    (∃ d u, Joint G F H d u ∧ Agrees G (F ⊔ H) (paint F H d u) z ∧
      ∀ i, ¬mark F H i → frequency (F ⊔ H) (d + flip u) i (1, 1) = 0) ↔
    ¬∃ i, Saturated F H (duet F H + z) i := by
  have claim := budget g p s fr (fun _ => 0)
  simp only [Nat.le_zero] at claim
  rw [claim]
  simp only [frequency_zero,Saturated]
  push Not
  rfl

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Support
