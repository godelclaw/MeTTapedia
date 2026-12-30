import MettapediaFourColor.LocalPortSpinTraceSum

/-!
# The orbit fields really are openings in the source graph
-/
namespace FourColor.Augment.Local.Port.Vertex.Spin
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Cube Loom

open Port.Dual
open Binary.Restore
namespace Mix
open Tally.Triad
variable {n : ℕ} {H : SimpleGraph (Point n)} {p q : Point n → Ink}

theorem seam_off (k : Fin (n + 1)) (v : Seam) : seam k v ≠ foot 0 := by
  induction k using Fin.cases with
  | zero =>
    rw [seam_zero]
    intro h
    have e : baseEnd v = (0 : Base) := Sum.inl.inj (Option.some.inj h)
    have a := congrArg Fin.val e
    simp [baseEnd] at a
  | succ k => rw [seam_next]; simp [tile,foot]

theorem band_off (j : Fin n) (u : Band) : Spin.window j u ≠ foot 0 := by
  rcases split_band u with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [at_start]; exact seam_off _ _
  rw [at_later]
  simp [tile,foot]

theorem link_off {u v : Point n} (e : link n chosen u v) : u ≠ foot 0 ∧ v ≠ foot 0 := by
  rcases e with ⟨b,h,rfl,rfl⟩|⟨j,b,_,rfl,rfl⟩|⟨i,rfl,rfl⟩
  · have t : (core ++ chosen).all (fun e => decide (e.1 ≠ 0 ∧ e.2 ≠ 0)) = true := by
      decide +kernel
    have a : b.1 ≠ 0 ∧ b.2 ≠ 0 := of_decide_eq_true (List.all_eq_true.mp t b h)
    simpa [foot] using a
  · exact ⟨band_off _ _,band_off _ _⟩
  exact ⟨seam_off _ _,by simp [foot,pole]⟩

theorem hole_eq : holeAt (source n) (foot 0) = net n chosen := by
  ext u v
  constructor
  · rintro ⟨a,b,t|⟨e,_⟩|⟨e,_⟩⟩
    · exact t
    · exact (a e).elim
    · exact (b e).elim
  intro t
  have a : u ≠ foot 0 ∧ v ≠ foot 0 :=
    t.2.elim link_off (fun e => (link_off e).symm)
  exact ⟨a.1,a.2,.inl t⟩

theorem input (i : Fin 5) : Input (source n) (foot 0) corner i (selected n i) :=
  ⟨by rw [hole_eq]; exact compatible n i,pattern n i⟩

theorem swap_route (i : Fin 5) : Vertex.Route (holeAt (source n) (foot 0))
    (before 0) (selected n i) := by
  rw [hole_eq]
  exact route n i

end Mix

end
end FourColor.Augment.Local.Port.Vertex.Spin
