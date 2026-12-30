import MettapediaFourColor.LocalPortPulsePeriod
import MettapediaFourColor.LocalPortTallyEdge

/-!
# Returning early suffices to colour the whole graph
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Pulse
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x i j : W} {p q : W → Ink}
  {a b c d e f : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)}
  {X : W → Prop} {C : Set W} {E : Finset G.Dart}

variable [Fintype W]

def Motion (G : SimpleGraph W) (x : W) (z : Fin 5 → W) (p : W → Ink) :=
  ∃ f : ℕ → W → Ink, f 0 = p ∧
    (∀ n, Turn G x (arrows G x) z (f n) (f (n+1))) ∧
    (∀ n, Vertex.Route (holeAt G x) p (f n)) ∧
    (∀ i j, Alike x (f i) (f j) → i % 20 = j % 20)

variable [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (con : G.Connected)
  (eq : (∑ i, G.degree i) + 12 = 6 * Fintype.card W)
include geo con eq

theorem escape (five : G.degree x = 5) (k : Ring G x z)
    (ok : Vertex.Proper (holeAt G x) p) :
    (∃ q, Vertex.Route (holeAt G x) p q ∧ Vertex.Proper G q) ∨
    (Motion G x z p ∧
      ∀ n q, Walk G x (arrows G x) z p n q → Alike x p q → 20 ∣ n) := by
  refine or_iff_not_imp_left.mpr fun no => ?_
  let S := Binary.reach (holeAt G x) p
  have hp : p ∈ S := Binary.member.mpr .refl
  have cl : Moment.Closed (holeAt G x) S :=
    ⟨fun _ h => Vertex.route_proper ok (Binary.member.mp h),
      fun _ h _ s => Binary.member.mpr ((Binary.member.mp h).tail s)⟩
  have l : Law G R x z S := ⟨saturation k cl (fun q h u => no ⟨_,Binary.member.mp h,u⟩),
    geo,con,five,by rw [degree_sum,eq]⟩
  obtain ⟨f,u,v,w,y⟩ := sequence l (directed G x) hp
  exact ⟨⟨f,u,v,fun n => (w n).1,y⟩,fun _ _ => period l (directed G x) hp⟩

theorem early (five : G.degree x = 5) (k : Ring G x z)
    (ok : Vertex.Proper (holeAt G x) p) {n : ℕ}
    (walk : Walk G x (arrows G x) z p n q)
    (back : Alike x p q) (off : ¬ 20 ∣ n) :
    ∃ r, Vertex.Route (holeAt G x) p r ∧ Vertex.Proper G r :=
  (escape geo con eq five k ok).resolve_right (fun v => off (v.2 n q walk back))


end
end FourColor.Augment.Local.Port.Vertex.Tally.Pulse
