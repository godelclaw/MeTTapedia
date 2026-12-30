import MettapediaFourColor.LocalPortDuplexImpossible

/-!
# Strict lower bounds on locked classes and moving vacancies
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Duplex
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore RimWord
variable {W : Type} {G H : SimpleGraph W} {x y i j : W} {p q r : W → Ink}
  {a b c d e f t : Ink} {z : Fin 6 → W} {S : Finset (W → Ink)}
  {w : Word 6}
variable [Fintype W] [G.LocallyFinite] {R : Data G}

open Binary

variable (geo : WheelGeometricDomain.Data R) (con : G.Connected)
  (eq : (∑ i, G.degree i) + 12 = 6 * Fintype.card W)
  (cuts : Binary.Restore.Cuts R)
include geo con eq cuts

theorem size_ne (a : Touch G x y) (cl : Moment.Closed (away2 G x y) S)
    (miss : ∀ q ∈ S, ¬ Vertex.Proper G q) : S.card ≠ 13824 := by
  intro u
  obtain ⟨v,h,rfl,rfl⟩ := Vertex.Exchange.Star.Double.read geo a.1 a.2.1 a.2.2
  exact impossible ⟨chart_window geo h (cuts _ h),geo,con,a.2.1,a.2.2,
    by rw [degree_sum,eq],cl,miss,u⟩

theorem escape (a : Touch G x y) (ok : Vertex.Proper (away2 G x y) p) :
    (∃ q, Vertex.Route (away2 G x y) p q ∧ Vertex.Proper G q) ∨
      ∃ n : ℕ, 2 ≤ n ∧ (sheets (away2 G x y) p).card = 216 * n := by
  refine or_iff_not_imp_left.mpr fun miss => ?_
  have cl : Moment.Closed (away2 G x y) (Binary.reach (away2 G x y) p) :=
    ⟨fun _ h => Vertex.route_proper ok (Binary.member.mp h),
      fun _ h _ s => Binary.member.mpr ((Binary.member.mp h).tail s)⟩
  have n := size_ne geo con eq cuts a cl (fun q h u => miss ⟨_,Binary.member.mp h,u⟩)
  have f : 0 < (Binary.reach (away2 G x y) p).card := by
    exact Finset.card_pos.mpr ⟨p,Binary.member.mpr .refl⟩
  obtain ⟨t,g⟩ := (contact geo con eq cuts a ok).resolve_left miss
  rw [Binary.accounting ok] at n f
  obtain ⟨v,h,rfl,rfl⟩ := Vertex.Exchange.Star.Double.read geo a.1 a.2.1 a.2.2
  rw [gaps (chart_window geo h (cuts _ h)) con] at n f
  exact ⟨t,by omega,g⟩

theorem moving (a : Touch G x y) (h : Binary.Restore.Sealed G S)
    {k : ℤ} (pos : 0 < k) (t : census G S x (96 * k)) : 2 ≤ k := by
  have m := ((t _ .refl).2 y a).2.1.pairs
  have ne := size_ne geo con eq cuts a (h.1 _ ⟨x,y,a,.inl rfl⟩)
    (fun q r => h.2 q (Binary.Restore.mem.mp r).1)
  unfold volume at m
  omega

end
end FourColor.Augment.Local.Port.Vertex.Tally.Duplex
