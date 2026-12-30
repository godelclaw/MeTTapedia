import MettapediaFourColor.LocalPortSpinSum

/-!
# Each of the five observations contributes to this reconstruction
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

theorem margin (n : ℕ) : Margin (net n chosen) (selected n) := by
  apply (full_margin (compatible n)).mp
  have t (s : Fin 5) : Conserves (holeAt (source n) (foot 0)) (extend (foot 0) (selected n s)) := by
    intro i j k a b c
    have d := (input (n := n) s).outer
    simp only [extend,ite_eq_right a.1,ite_eq_right b.1,ite_eq_right c.1]
    exact (same_three _ _ _ (d a) (d b) (d c)).1
  have a : Regular (holeAt (source n) (foot 0)) (assembled n) :=
    Tally.Triad.necessary (weighted t Tally.Triad.alternating)
      (b := potential n) (fun _ _ h => readout h.2.2)
  rw [← hole_eq]
  intro i j k b c d
  rw [← outer_read (selected n) Tally.Triad.alternating b.1 c.1 d.1]
  exact a b c d

def witnessA : Fin 5 → Base := ![1,4,3,2,4]
def witnessB : Fin 5 → Base := ![31,40,8,34,62]

theorem distinguish (n : ℕ) (i : Fin 5) : ∃ u v : Point n, u ≠ foot 0 ∧ v ≠ foot 0 ∧
    (∀ j, selected n j u = selected n j v ↔ j ≠ i) ∧ potential n u ≠ potential n v := by
  have t : ∀ i, witnessA i ≠ 0 ∧ witnessB i ≠ 0 ∧
      (∀ j, first j (witnessA i) = first j (witnessB i) ↔ j ≠ i) ∧
      headValue (witnessA i) ≠ headValue (witnessB i) := by decide +kernel
  obtain ⟨a,b,c,d⟩ := t i
  exact ⟨foot (witnessA i),foot (witnessB i),by simpa [foot] using a,by simpa [foot] using b,
    fun j => by rw [read_first,read_first]; exact c j,d⟩

theorem no_omission (n : ℕ) (i : Fin 5) :
    ¬ ∃ f : ({j : Fin 5 // j ≠ i} → Ink) → Ink, ∀ u : Point n, u ≠ foot 0 →
      f (fun j => selected n j.val u) = potential n u := by
  rintro ⟨f,h⟩
  obtain ⟨u,v,a,b,c,d⟩ := distinguish n i
  exact d ((h u a).symm.trans ((congrArg f (funext fun j => (c _).mpr j.property)).trans (h v b)))

theorem combine_turns (n : ℕ) :
    (∀ a b, Walk (net n chosen) (before 0) a → Vertex.Step (net n chosen) a b → Full Rim b) ∧
    (∀ i, Walk (net n chosen) (before 0) (raw n i) ∧
      Vertex.Route (holeAt (source n) (foot 0)) (before 0) (selected n i) ∧
      Input (source n) (foot 0) corner i (selected n i)) ∧
    Margin (net n chosen) (selected n) ∧
    Vertex.Proper (source n) (potential n) ∧
    ∀ ⦃i j⦄, (source n).Adj i j → potential n i + potential n j = decode (assembled n) i j :=
  ⟨fun _ _ h e => last_blocked limits h e,fun i => ⟨history n i,swap_route i,input i⟩,
    margin n,coloured n,fun _ _ a => readout a⟩

end Mix

end
end FourColor.Augment.Local.Port.Vertex.Spin
