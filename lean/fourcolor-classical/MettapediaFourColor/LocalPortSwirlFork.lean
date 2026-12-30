import MettapediaFourColor.LocalPortSwirlResult
import MettapediaFourColor.LocalPortTriadStrandPatch

/-!
# Two vertex cuts defeat the twenty-turn obstruction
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

open Tally.Triad.Strand
namespace Fork

def west (u : Pt) := Patch.west u.val
def east (u : Pt) := Patch.east u.val
def paint (u : Pt) := Patch.fixed u.val (word 1 u)

def runs := Strand.Match (offset (field 0)) (field 1) (offset (field 2)) west east paint

def near (i j : Pt) :=
  Strand.Match (offset (readEdge 0)) (readEdge 1) (offset (readEdge 2)) west east paint i j

instance test (i j : Pt) : Decidable (near i j) := by
  unfold near Strand.Match
  infer_instance

theorem ok (t : near u v) : runs u v := by
  unfold runs
  rw [read_field]
  exact t

theorem turn (h : runs u v) : runs v u :=
  h.turn (offset_symm (mirrored _ _)) (mirrored _ _) (offset_symm (mirrored _ _))

set_option maxRecDepth 8192 in
theorem local_checks :
    (core ++ chosen).all (fun e => decide (30 < e.1.val ∧ 30 < e.2.val ∨ near e.1 e.2)) = true ∧
    ∀ i, near 0 (site i) := by
  decide +kernel

theorem works : Works source (offset (field 0)) (field 1) (offset (field 2)) west east paint := by
  have inside {i j : Pt} (h : (i,j) ∈ core ++ chosen) (e : source.Adj i j) : runs i j := by
    have t : 30 < i.val ∧ 30 < j.val ∨ near i j :=
      of_decide_eq_true ((List.all_eq_true.mp local_checks.1) (i,j) h)
    rcases t with ⟨l,r⟩|q
    · obtain ⟨a,b,c⟩ := Patch.remote l (word 1 i)
      obtain ⟨d,f,g⟩ := Patch.remote r (word 1 j)
      have k : i ≠ 0 := by intro n; subst i; exact (by decide : ¬ 30 < (0 : Pt).val) l
      have m : j ≠ 0 := by intro n; subst j; exact (by decide : ¬ 30 < (0 : Pt).val) r
      exact Patch.quiet (a.trans d.symm) (b.trans f.symm) c g
        (by simp [field,extend,k,m]) ((input 1).outer ⟨k,m,e⟩)
    exact ok q
  intro i j e
  rcases e.2 with (u|u)|(u|u)|⟨rfl,k,rfl⟩|⟨rfl,k,rfl⟩
  · exact inside (List.mem_append_left _ u) e
  · exact turn (inside (List.mem_append_left _ u) e.symm)
  · exact inside (List.mem_append_right _ u) e
  · exact turn (inside (List.mem_append_right _ u) e.symm)
  · exact ok (local_checks.2 k)
  · exact turn (ok (local_checks.2 k))

end Fork

end
end FourColor.Augment.Local.Port.Vertex.Swirl
