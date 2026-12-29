import MettapediaFourColor.LocalPortCubeFour
import MettapediaFourColor.LocalPortCubeDisk

/-!
# A geometric dichotomy at two adjacent vertices of degree five
-/
namespace FourColor.Augment.Local.Port.Vertex.Cube
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}

open Vertex.Exchange.Star.Double
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Fin.NatCast Height.Flood EvenWheelBoundaryReading
open Wheel Wheel.Parallel Plate

variable {G : SimpleGraph W} [G.LocallyFinite] {R : Data G} {u : Fin 8 → W}

theorem reads (h : disk.Chart R u) (good : Vertex.Proper G q) :
    Chamber.Fill (q ∘ u ∘ disk.rim) := by
  have check (c : Fin 2) (j : Fin 8) (v : disk.AtCell c j) :
      q (u (disk.base c)) ≠ q (u j) := good (h.adj v)
  exact ⟨q (u 0),q (u 1),check 0 1 (by decide +kernel),check 0 2 (by decide +kernel),
    check 0 3 (by decide +kernel),check 0 4 (by decide +kernel),check 0 5 (by decide +kernel),
    check 1 5 (by decide +kernel),check 1 6 (by decide +kernel),check 1 7 (by decide +kernel),
    check 1 2 (by decide +kernel)⟩

/-- An immediate solution changes a single current two-colour component
and assigns the two missing vertices. -/
def Immediate (G : SimpleGraph W) (u : Fin 8 → W) (p : W → Ink) :=
  ∃ q r, Vertex.Step (disk.chartGraph G u) p q ∧ Vertex.Proper G r ∧
    ∀ i, ¬disk.support u i → r i = q i

def Rigid (G : SimpleGraph W) (u : Fin 8 → W) (p : W → Ink) :=
  let J := disk.chartGraph G u
  Linked J p (u ∘ disk.rim) ∧
    ∀ q, Vertex.Proper G q → Spectrum J p q ∧ Turns J p q ∧
      ¬Free J p q ∧
      ∃ i j k, J.Adj i j ∧ J.Adj j k ∧ J.Adj k i ∧
        ∀ w, Trace J p q w → w i j + w j k + w k i = 1

/-- The two phases may each contain several components. -/
def DoubleStep (G : SimpleGraph W) (u : Fin 8 → W) (p : W → Ink) :=
  ∃ q r, Two (disk.chartGraph G u) p q ∧ Vertex.Proper G r ∧
    ∀ i, ¬disk.support u i → r i = q i

def Wide (G : SimpleGraph W) (u : Fin 8 → W) (p : W → Ink) :=
  let J := disk.chartGraph G u
  ∀ q, Vertex.Proper G q → Nine J p q ∧ FullSide J p q

variable [Finite W] (geo : WheelGeometricDomain.Data R) (h : disk.Chart R u)
include geo h

theorem decide_pair (int : Contour.Integrates (disk.chartGraph G u))
    (ok : Vertex.Proper (disk.chartGraph G u) p) (e : p ∘ u ∘ disk.rim = doubleWord) :
    Immediate G u p ∨ Rigid G u p := by
  have ring : Rim (disk.chartGraph G u) (u ∘ disk.rim) := h.sides geo room
  by_cases both : Linked (disk.chartGraph G u) p (u ∘ disk.rim)
  · refine .inr ⟨both,?_⟩
    intro q good
    have finish : Vertex.Proper (disk.chartGraph G u) q := fun _ _ ij => good ij.2.2
    have fill := reads h good
    have hit := turns int ring ok e both finish fill
    exact ⟨four int ring ok e both finish fill,hit,
      fun free => no_turn ((independent_free ok).mpr free) hit,odd int ring ok e both finish fill⟩
  obtain ⟨q,step,fill⟩ := direct e both
  have finish : Vertex.Proper (disk.chartGraph G u) q := by
    obtain ⟨a,_,i,rfl⟩ := step
    exact Vertex.flip_proper ok
  obtain ⟨r,good,agree⟩ := h.restore geo room finish (possible fill)
  exact .inl ⟨q,r,step,good,agree⟩

/-- Two phases suffice exactly when some complete solution avoids
one comparison. The quantifier runs over all colouring classes. -/
theorem short_iff (ok : Vertex.Proper (disk.chartGraph G u) p) :
    DoubleStep G u p ↔ ∃ q, Vertex.Proper G q ∧ Gap (disk.chartGraph G u) p q := by
  constructor
  · rintro ⟨q,r,t,good,agree⟩
    obtain ⟨a,b,x,y,no⟩ := gap ok t
    refine ⟨r,good,a,b,x,y,?_⟩
    intro i j ij e
    unfold name
    rw [agree _ ij.1,agree _ ij.2.1]
    exact no ij e
  rintro ⟨q,good,g⟩
  have fin : Vertex.Proper (disk.chartGraph G u) q := fun _ _ ij => good ij.2.2
  obtain ⟨t,path,fill⟩ := (two_iff (z := u ∘ disk.rim) ok).mpr ⟨q,fin,reads h good,g⟩
  have legal : Vertex.Proper (disk.chartGraph G u) t := by
    obtain ⟨_,_,_,_,f⟩ := path
    exact f.2.1
  obtain ⟨r,f,k⟩ := h.restore geo room legal (possible fill)
  exact ⟨t,r,path,f,k⟩

theorem wide_iff (tri : Triangles (disk.chartGraph G u))
    (ok : Vertex.Proper (disk.chartGraph G u) p) :
    Wide G u p ↔ ¬DoubleStep G u p := by
  rw [short_iff geo h ok]
  constructor
  · rintro wide ⟨q,good,g⟩
    exact nine_iff.mp (wide q good).1 g
  intro no q good
  have fin : Vertex.Proper (disk.chartGraph G u) q := fun _ _ ij => good ij.2.2
  have all : Nine (disk.chartGraph G u) p q := nine_iff.mpr (fun g => no ⟨q,good,g⟩)
  exact ⟨all,fifth tri ok fin all⟩

theorem two_or_five (int : Contour.Integrates (disk.chartGraph G u))
    (tri : Triangles (disk.chartGraph G u)) (ok : Vertex.Proper (disk.chartGraph G u) p)
    (e : p ∘ u ∘ disk.rim = doubleWord) :
    DoubleStep G u p ∨ (Rigid G u p ∧ Wide G u p) := by
  by_cases win : DoubleStep G u p
  · exact .inl win
  have wide := (wide_iff geo h tri ok).mpr win
  rcases decide_pair geo h int ok e with ⟨q,r,step,good,k⟩|must
  · obtain ⟨a,nz,i,rfl⟩ := step
    have d := Vertex.flip_proper (r := i) (a := a) ok
    exfalso
    refine win ⟨_,r,⟨a,a,_,⟨nz,d,?_⟩,nz,d,fun _ => .inl rfl⟩,good,k⟩
    intro j
    unfold Vertex.flip
    split <;> simp
  exact .inr ⟨must,wide⟩

end
end FourColor.Augment.Local.Port.Vertex.Cube
