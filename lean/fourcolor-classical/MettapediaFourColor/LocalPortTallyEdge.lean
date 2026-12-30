import MettapediaFourColor.LocalPortTallyOffset

/-!
# Necessary multiplicities for one contact or a connected chain
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x i j : W} {p q : W → Ink}
  {a b c d e : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)}

open Binary
variable {y : W} {v : Fin 6 → W} {u : W → Ink}

variable [Fintype W] [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (con : G.Connected)
  (eq : (∑ i, G.degree i) + 12 = 6 * Fintype.card W)
  (cuts : Binary.Restore.Cuts R)
include geo con eq cuts


/-- Keep the very same scale along all paths in the adjoining fives.
Only multiples of 96 can occur. -/
theorem vacancies (a : Touch G x y) (ok : Vertex.Proper (away2 G x y) p) :
    (∃ q, Journey G p q ∧ Vertex.Proper G q) ∨
    ∃ S : Finset (W → Ink), (∀ q, q ∈ S ↔ Journey G p q) ∧
      Binary.Restore.Sealed G S ∧ ∃ n : ℤ, 0 < n ∧ census G S x (96 * n) := by
  rcases alternatives geo cuts a ok with h | ⟨S,h,m,k,u,v⟩
  · exact .inl h
  obtain ⟨j,rfl⟩ := sealed geo con eq a m v
  exact .inr ⟨S,h,m,j,by omega,v⟩

theorem divisor (a : Touch G x y)
    (cl : Moment.Closed (away2 G x y) S) (miss : ∀ q ∈ S, ¬ Vertex.Proper G q) :
    13824 ∣ S.card := by
  have sm : away2 G x y ≤ holeAt G x := by rw [away2,swap]; exact sub _ _
  obtain ⟨k,b⟩ := Binary.Restore.balance geo cuts a.1 a.2.1 a.2.2 cl le_rfl miss
  have u := quantum geo con eq a.2.1 (Binary.Restore.closed sm cl) miss b.singles
  have e : keep (away2 G x y) S = S := by
    ext q
    exact Binary.Restore.mem.trans ⟨And.left,fun h => ⟨h,cl.good q h⟩⟩
  have m := b.pairs
  rw [volume,e] at m
  omega

/-- Count actual edge records. Each record forgets four shifts
of the connected exterior and the two independent unused labels. -/
theorem contact (a : Touch G x y) (ok : Vertex.Proper (away2 G x y) p) :
    (∃ q, Vertex.Route (away2 G x y) p q ∧ Vertex.Proper G q) ∨
      216 ∣ (sheets (away2 G x y) p).card := by
  refine or_iff_not_imp_left.mpr fun miss => ?_
  have cl : Moment.Closed (away2 G x y) (Binary.reach (away2 G x y) p) :=
    ⟨fun _ h => Vertex.route_proper ok (Binary.member.mp h),
      fun _ h _ s => Binary.member.mpr ((Binary.member.mp h).tail s)⟩
  have d := divisor geo con eq cuts a cl (fun q h u => miss ⟨_,Binary.member.mp h,u⟩)
  rw [Binary.accounting ok] at d
  obtain ⟨v,h,rfl,rfl⟩ := Vertex.Exchange.Star.Double.read geo a.1 a.2.1 a.2.2
  rw [gaps (chart_window geo h (cuts _ h)) con] at d
  omega

theorem repairs (a : Touch G x y) (ok : Vertex.Proper (away2 G x y) p)
    (odd : ¬ 216 ∣ (sheets (away2 G x y) p).card) :
    ∃ q, Vertex.Route (away2 G x y) p q ∧ Vertex.Proper G q :=
  (contact geo con eq cuts a ok).resolve_right odd

end
end FourColor.Augment.Local.Port.Vertex.Tally
