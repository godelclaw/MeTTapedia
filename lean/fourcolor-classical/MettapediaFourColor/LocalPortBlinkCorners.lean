import MettapediaFourColor.LocalPortBlinkFaces
import MettapediaFourColor.LocalPortTallySphere

/-!
# Following every third corner at once
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Blink
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x y u v : W} {p q : W → Ink}
  {a b c d t : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)} {i : Fin 5}
theorem Return.at_neighbour (h : Return G x z p q) (l : Ring G x z)
    (ey : G.Adj x y) : q y = p y := by
  obtain ⟨j,rfl⟩ := l.full _ ey
  exact h.border j

/-- A triangle touching two neighbours of the vacancy. -/
def Corner (G : SimpleGraph W) (x v w u : W) :=
  G.Adj x v ∧ G.Adj x w ∧ G.Adj v w ∧ G.Adj u v ∧ G.Adj u w ∧ u ≠ x

theorem Corner.symm {w : W} (h : Corner G x y w u) : Corner G x w y u :=
  ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.2.1,h.2.2.2.1,h.2.2.2.2.2⟩

theorem ordered (l : Ring G x z) (h : Tip G x z i u) (hp : Vertex.Proper (holeAt G x) p)
    (hq : Vertex.Proper (holeAt G x) q) (k : Return G x z p q)
    (v : Ink) (e : v ≠ p (z i)) (f : v ≠ p (z (i + 1))) :
    q u = v ↔ p u ≠ v := by
  have a : p u ≠ p (z i) := hp ⟨h.off,(l.center _).ne.symm,h.near⟩
  have b : p u ≠ p (z (i + 1)) := hp ⟨h.off,(l.center _).ne.symm,h.far⟩
  have c : q u ≠ p (z i) := k.border i ▸
    hq (show (holeAt G x).Adj u (z i) from
      ⟨h.off,(l.center _).ne.symm,h.near⟩)
  have d : q u ≠ p (z (i + 1)) := k.border (i + 1) ▸
    hq (show (holeAt G x).Adj u (z (i + 1)) from
      ⟨h.off,(l.center _).ne.symm,h.far⟩)
  have n : p (z i) ≠ p (z (i + 1)) :=
    hp ⟨(l.center _).ne.symm,(l.center _).ne.symm,l.rim _⟩
  have all : Names (p (z i)) (p (z (i + 1))) (p u) (q u) :=
    ⟨n,a.symm,c.symm,b.symm,d.symm,(k.tips _ _ h).symm⟩
  exact ⟨fun j t => k.tips _ _ h (j.trans t.symm),fun t =>
    (((all.cover v).resolve_left e).resolve_left f |>.resolve_left t.symm).symm⟩

/-! ## All third corners in spherical geometry -/

variable {w : W}

/-- The two sites defining the corner are different from a second centre. -/
def Sight (G : SimpleGraph W) (x y u : W) :=
  ∃ v w, v ≠ y ∧ w ≠ y ∧ Corner G x v w u

def View (G : SimpleGraph W) (x y u : W) :=
  Sight G x y u ∨ Sight G y x u

def Cyclic (G : SimpleGraph W) (z : Fin 5 → W) :=
  ∀ i j, G.Adj (z i) (z j) → j = i + 1 ∨ i = j + 1

theorem corner_flip (l : Ring G x z) (k : Cyclic G z)
    (hp : Vertex.Proper (holeAt G x) p) (hq : Vertex.Proper (holeAt G x) q)
    (f : Return G x z p q)
    (h : Corner G x v w u) (a : p x ≠ p v) (b : p x ≠ p w) :
    q u = q x ↔ p u ≠ p x := by
  obtain ⟨j,rfl⟩ := l.full _ h.1
  obtain ⟨i,rfl⟩ := l.full _ h.2.1
  rw [f.center]
  rcases k j i h.2.2.1 with rfl|rfl
  · exact ordered l ⟨h.2.2.2.2.2,h.2.2.2.1,h.2.2.2.2.1⟩ hp hq f _ a b
  · exact ordered l ⟨h.2.2.2.2.2,h.2.2.2.2.1,h.2.2.2.1⟩ hp hq f _ b a

/-! ## Keep the same defect while exchanging the outer colours -/

def defect (G : SimpleGraph W) (x y : W) (S : Finset (W → Ink)) :=
  (keep (holeAt G x) S).filter (Vertex.Proper (holeAt G y))

theorem member_defect : p ∈ defect G x y S ↔
    p ∈ S ∧ Vertex.Proper (holeAt G x) p ∧ Vertex.Proper (holeAt G y) p := by
  simp only [defect,Finset.mem_filter,Binary.Restore.mem,and_assoc]

theorem reverse_defect (G : SimpleGraph W) (x y : W) (S : Finset (W → Ink)) :
    defect G x y S = defect G y x S := by
  ext p
  simp only [member_defect]
  exact and_congr_right (fun _ => and_comm)

theorem same_name (no : ∀ p ∈ S, ¬ Vertex.Proper G p) (h : p ∈ defect G x y S) :
    p x = p y := by
  obtain ⟨hp,a,b⟩ := member_defect.mp h
  by_contra e
  apply no p hp
  intro i j ij
  by_cases u : i = x
  · subst i
    by_cases v : j = y
    · exact v.symm ▸ e
    exact b ⟨fun c => e (congrArg p c),v,ij⟩
  by_cases v : j = x
  · subst j
    by_cases w : i = y
    · exact w.symm ▸ Ne.symm e
    exact b ⟨w,fun c => e (congrArg p c),ij⟩
  exact a ⟨u,v,ij⟩

theorem stays (r : Ring G x z) (m : Return G x z p q)
    (a : Vertex.Proper (holeAt G x) q) (b : Vertex.Proper (holeAt G y) p) :
    Vertex.Proper (holeAt G y) q := by
  rintro i j ⟨u,v,ij⟩
  by_cases l : i = x
  · subst i
    rw [m.center,m.at_neighbour r ij]
    exact b ⟨u,v,ij⟩
  by_cases k : j = x
  · subst j
    rw [m.center,m.at_neighbour r ij.symm]
    exact b ⟨u,v,ij⟩
  exact a ⟨l,k,ij⟩

/-- All assignments are for the same graph with one distinguished edge.
One permutation changes every indicated bit, including in overlapping triangles. -/
def Toggles (G : SimpleGraph W) (x y : W) (S : Finset (W → Ink)) :=
  ∃ f : (W → Ink) → W → Ink, Set.InjOn f ↑(defect G x y S) ∧
    ∀ p ∈ defect G x y S, f p ∈ defect G x y S ∧ f p x = p x ∧
    (∀ v, G.Adj x v → f p v = p v) ∧
    ∀ u, Sight G x y u → (f p u = f p x ↔ p u ≠ p x)

end
end FourColor.Augment.Local.Port.Vertex.Tally.Blink
