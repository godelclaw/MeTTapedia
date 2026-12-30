import MettapediaFourColor.LocalPortTriadFive

/-!
# Forced dissent and simultaneous cancellations at arbitrary openings
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Triad
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Dual.Moment Binary.Restore
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry G)
  {H : SimpleGraph (Face D)} (read : ReadsGraph D H)
  {I : Type} [Fintype I] {F : I → Face D → Face D → Trit} {c : I → Trit}
  {f : Face D → Face D → Trit}
  {x : Face D} {z : Fin 5 → Face D} {K : I → Fin 5} {P : I → Face D → Ink}
  {A : Fin 5 → Face D → Ink}

def SplitAt (D : Data G) (x : Face D) (A : Fin 5 → Face D → Ink) (i : V) :=
  ∃ u v w, Meeting D i u v w ∧ u ≠ x ∧ v ≠ x ∧ w ≠ x ∧ Dissent (votes A u v w)

def Trapped (D : Data G) (H : SimpleGraph (Face D)) (x : Face D) (z : Fin 5 → Face D) :=
    ∀ A : Fin 5 → Face D → Ink, (∀ s, Input H x z s (A s)) →
    ∃ i j, i ≠ j ∧ SplitAt D x A i ∧ SplitAt D x A j

def Across (D : Data G) (H : SimpleGraph (Face D)) :=
    ∀ (I : Type) [Fintype I] (x : I → Face D) (z : I → Fin 5 → Face D)
      (K : I → Fin 5) (P : I → Face D → Ink),
      (∀ s, Blink.Disk H (x s) (z s)) → (∀ s, Input H (x s) (z s) (K s) (P s)) →
      ∀ c : I → Trit, ∃ i j, i ≠ j ∧ ZeroAt D (combine (fun s => extend (x s) (P s)) c) i ∧
        ZeroAt D (combine (fun s => extend (x s) (P s)) c) j

include read in
theorem split (t : ∀ s, Input H x z s (A s)) {i : V} (h : Collision D x A alternating i) :
    SplitAt D x A i := by
  obtain ⟨u,v,w,a,l,m,n,o⟩ := h
  obtain ⟨b,e,f⟩ := borders read a
  exact ⟨u,v,w,a,l,m,n,(signs_at (fun s => (t s).outer) ⟨l,m,b⟩ ⟨m,n,e⟩ ⟨n,l,f⟩).mp o⟩

include sphere g read

theorem five_sum (k : Blink.Disk H x z) (t : ∀ s, Input H x z s (A s)) :
    Realised H (fieldSum x A alternating) ↔ Margin (holeAt H x) A := by
  rw [realise_sum sphere g read k.toRing k.cycle (K := id) t,
    and_iff_right five_rim,full_margin (fun s => (t s).outer)]

theorem cannot_five (no : ¬∃ b, Vertex.Proper H b) (k : Blink.Disk H x z) :
    Trapped D H x z := by
  intro A t
  rcases spectrum sphere g read k.toRing k.cycle t five_rim with ⟨v,a,_⟩|⟨i,j,e,b,d⟩
  · exact (no ⟨_,a⟩).elim
  exact ⟨i,j,e,split read t b,split read t d⟩

theorem across (no : ¬∃ b, Vertex.Proper H b) : Across D H := by
  intro I _ X Z K P d t c
  have a (s) := (t s).sums (d s).toRing (d s).cycle
  exact (zero_pair sphere g read a (fun i => mirrored (X i) (P i)) c).resolve_left
    fun ⟨_,h,_⟩ => no ⟨_,h⟩


end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
