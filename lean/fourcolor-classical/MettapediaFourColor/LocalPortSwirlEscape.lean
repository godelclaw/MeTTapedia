import MettapediaFourColor.LocalPortSwirlBlock
import MettapediaFourColor.LocalPortSpinTwo

/-!
# A different choice of component gives a two-step repair
-/
namespace FourColor.Augment.Local.Port.Vertex.Swirl
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Tally Tally.Triad

open Cube Loom
open Spin (wire Stable pull Solitary)
open Port.Dual Binary.Restore
variable {H : SimpleGraph Pt} {u v : Pt} {p q : Pt → Ink}


def one (x : Pt) := if x = 9 then Crown.ink 3 else before 0 x
def two (x : Pt) := if x = 2 then Crown.ink 1 else one x
def filled (x : Pt) := if x = 0 then Crown.ink 2 else two x

def tested (p : Pt → Ink) :=
  (core ++ chosen).all (fun e => decide (p e.1 ≠ p e.2)) = true

theorem test_edge (k : tested p) (e : wire core u v ∨ wire chosen u v) : p u ≠ p v := by
  have h {i j} (m : (i,j) ∈ core ++ chosen) : p i ≠ p j :=
    of_decide_eq_true (List.all_eq_true.mp k _ m)
  rcases e with (a|a)|(a|a)
  · exact h (List.mem_append_left _ a)
  · exact (h (List.mem_append_left _ a)).symm
  · exact h (List.mem_append_right _ a)
  · exact (h (List.mem_append_right _ a)).symm

theorem test_outside (k : tested p) : Vertex.Proper outside p := by
  rintro i j ⟨a,b,_,e|e|⟨rfl,_⟩|⟨rfl,_⟩⟩
  · exact test_edge k (.inl e)
  · exact test_edge k (.inr e)
  · exact (a rfl).elim
  · exact (b rfl).elim

set_option maxRecDepth 8192 in
theorem unlocked : Vertex.Proper outside one ∧ Vertex.Proper outside two ∧
    Vertex.Proper source filled := by
  have last : ∀ i, filled 0 ≠ filled (site i) := by decide +kernel
  have ok : tested filled := by unfold tested; decide +kernel
  refine ⟨test_outside (by unfold tested; decide +kernel),
    test_outside (by unfold tested; decide +kernel),?_⟩
  rintro i j ⟨_,h|h|⟨rfl,k,rfl⟩|⟨rfl,k,rfl⟩⟩
  · exact test_edge ok (.inl h)
  · exact test_edge ok (.inr h)
  · exact last _
  · exact (last _).symm

theorem escape : Vertex.Step outside (before 0) one ∧ Vertex.Step outside one two ∧
    (∀ i : Pt, i ≠ 0 → two i = filled i) ∧ Vertex.Proper source filled :=
  ⟨Spin.one_site (proper limits 0) unlocked.1 9 (by decide +kernel),
    Spin.one_site unlocked.1 unlocked.2.1 2 (by decide +kernel),
    by decide +kernel,unlocked.2.2⟩

end
end FourColor.Augment.Local.Port.Vertex.Swirl
