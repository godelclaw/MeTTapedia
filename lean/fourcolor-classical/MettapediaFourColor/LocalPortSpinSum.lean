import MettapediaFourColor.LocalPortSpinDomain

/-!
# Reading the five-field sum on every edge for every length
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

def assembled (n : ℕ) :=
  fieldSum (foot 0) (selected n) Tally.Triad.alternating

theorem read_band (j : Fin n) (x : Band) :
    potential n (Spin.window j x) = bandValue x :=
  congrFun (linked_output.span j) x

theorem input_band (j : Fin n) (x : Band) (s : Fin 5) :
    selected n s (Spin.window j x) = bandInput s x := by
  rw [selected_eq]
  exact congrFun ((linked_inputs s).span j) x

theorem read_seam (i : Seam) :
    potential n (seam (Fin.last n) i) = headValue (baseEnd i) := linked_output.see _ _

theorem input_seam (i : Seam) (s : Fin 5) :
    selected n s (seam (Fin.last n) i) = first s (baseEnd i) := by
  rw [selected_eq]
  exact (linked_inputs s).see _ _

theorem read_first (s : Fin 5) (i : Base) : selected n s (foot i) = first s i := by
  rw [selected_eq]
  rfl

theorem read_pole (s : Fin 5) : selected n s pole = lastColour s := by
  rw [selected_eq]
  rfl

theorem actual {u v : Point n} (e : link n chosen u v) :
    potential n u + potential n v = decode (assembled n) u v := by
  obtain ⟨a,b⟩ := link_off e
  unfold Tally.Triad.decode assembled fieldSum combine
  rw [form]
  simp only [extend,ite_eq_right a,ite_eq_right b,hue]
  rcases e with ⟨k,h,rfl,rfl⟩|⟨j,k,h,rfl,rfl⟩|⟨i,rfl,rfl⟩
  · simp only [read_first]
    exact first_edges k h
  · simp only [read_band,input_band]
    exact strip_edges k h
  simp only [read_seam,input_seam,read_pole]
  exact final_edges _

theorem to_rim {u : Point n} (m : Rim u) :
    potential n (foot 0) + potential n u = decode (assembled n) (foot 0) u := by
  obtain ⟨i,rfl⟩ := m
  unfold Tally.Triad.decode assembled fieldSum combine
  rw [form]
  simp only [extend,ite_true,read_first]
  exact rim_edges i

theorem readout {u v : Point n} (a : (source n).Adj u v) :
    potential n u + potential n v = decode (assembled n) u v := by
  have rot : decode (assembled n) u v = decode (assembled n) v u :=
    decoded_symm (field_symm (foot 0) (selected n) Tally.Triad.alternating) u v
  rcases a with t|⟨h,m⟩|⟨h,m⟩
  · rcases t.2 with e|e
    · exact actual e
    rw [add_comm,rot]
    exact actual e
  · rw [h]; exact to_rim m
  rw [add_comm,rot,h]
  exact to_rim m

theorem coloured (n : ℕ) : Vertex.Proper (source n) (potential n) := by
  intro u v e b
  exact bright _ ((readout e).symm.trans ((ink_zero _ _).mpr b))

end Mix

end
end FourColor.Augment.Local.Port.Vertex.Spin
