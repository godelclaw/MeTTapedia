import MettapediaFourColor.LocalPortChamberRing
import MettapediaFourColor.LocalPortChamberOrbit

/-!
# Exact reconstruction at the adjacent centres

The two new colours must be chosen jointly. The same choice that
passes the boundary test paints every dart of both pentagons and
leaves every other face colour unchanged.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y t : V} {u' : Fin 6 ↪ V}


def line (b : Joined G (around D) v) (q : Face D → Ink) :=
  ∀ l : G.Dart, hub b (left D l) → q (left D l) ≠ q (outer D l)

def chosen (w : RimWord.Word 6) (A B : Ink) :=
  A ≠ B ∧ A ≠ w 0 ∧ A ≠ w 1 ∧ A ≠ w 2 ∧ A ≠ w 3 ∧
    B ≠ w 3 ∧ B ≠ w 4 ∧ B ≠ w 5 ∧ B ≠ w 0

include sphere g in
theorem line_iff : line b q ↔ chosen (q ∘ row b) (q (top b)) (q (bottom b)) := by
  have x := corner sphere g b.top.lm b.bottom.ij b.top.rm b.bottom.ri
  have y := corner sphere g b.bottom.lm b.top.ij b.bottom.rm b.top.ri
  unfold chosen
  rw [read_row]
  simp only [Function.comp_apply,Matrix.cons_val]
  have edges (l : G.Dart) (a : left D l = top b) (h : line b q) :
      q (top b) ≠ q (outer D l) := by
    rw [← a]; exact h l (.inl a)
  have lower (l : G.Dart) (a : left D l = bottom b) (h : line b q) :
      q (bottom b) ≠ q (outer D l) := by
    rw [← a]; exact h l (.inr a)
  constructor
  · intro h
    refine ⟨h (dart b.top.mi) (.inl rfl),?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact edges (dart b.top.lm) ((pentagon b.top _).mpr (by simp)) h
    · exact edges (dart b.top.kl) ((pentagon b.top _).mpr (by simp)) h
    · exact edges (dart b.top.jk) ((pentagon b.top _).mpr (by simp)) h
    · rw [y]
      exact edges (dart b.top.ij) ((pentagon b.top _).mpr (by simp)) h
    · exact lower (dart b.bottom.lm) ((pentagon b.bottom _).mpr (by simp)) h
    · exact lower (dart b.bottom.kl) ((pentagon b.bottom _).mpr (by simp)) h
    · exact lower (dart b.bottom.jk) ((pentagon b.bottom _).mpr (by simp)) h
    · rw [x]
      exact lower (dart b.bottom.ij) ((pentagon b.bottom _).mpr (by simp)) h
  rintro ⟨ab,h0,h1,h2,h3,k3,k4,k5,k0⟩ l (r|r)
  · rw [r]
    rcases (pentagon b.top l).mp r with rfl|rfl|rfl|rfl|rfl
    · exact ab
    · rwa [← y]
    · exact h2
    · exact h1
    exact h0
  rw [r]
  rcases (pentagon b.bottom l).mp r with rfl|rfl|rfl|rfl|rfl
  · exact ab.symm
  · rwa [← x]
  · exact k5
  · exact k4
  exact k3

def whole (D : Data G) (q : Face D → Ink) :=
  ∀ l : G.Dart, q (left D l) ≠ q (outer D l)

def keeps (b : Joined G (around D) v) (p q : Face D → Ink) :=
  ∀ u, ¬hub b u → q u = p u

include sphere g in
theorem agree (f : Figure G v index8 u' net8) (k : keeps b p q) :
    q ∘ row b = p ∘ row b := by
  funext i
  apply k
  intro h
  have t := (interior b (l := wires b i) h).2
  rw [tip sphere g b f] at t
  exact f.tips.away _ t

include sphere g in
theorem rebuild (f : Figure G v index8 u' net8) (ok : Vertex.Proper (outsideGraph D v) p) :
    Fill (p ∘ row b) ↔ ∃ q, keeps b p q ∧ whole D q := by
  constructor
  · rintro ⟨a,c,good⟩
    let q (u : Face D) := if u = top b then a else if u = bottom b then c else p u
    have away : top b ≠ bottom b :=
      BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sphere (dart b.top.mi)
    have k : keeps b p q := by
      intro u e
      simp only [hub,not_or] at e
      simp [q,e.1,e.2]
    have both : line b q := by
      apply (line_iff sphere g b).mpr
      rw [agree sphere g b f k,show q (top b) = a by simp [q],
        show q (bottom b) = c by simp [q,away.symm]]
      exact good
    refine ⟨q,k,fun l => ?_⟩
    by_cases h : hub b (left D l)
    · exact both l h
    by_cases t : hub b (outer D l)
    · exact (both l.symm t).symm
    rw [k _ h,k _ t]
    exact ok (outside_link sphere (S := (· ∈ rimSet v)) (e := l)
      (fun r => (internal b f l r).elim h t))
  rintro ⟨q,k,c⟩
  have h := (line_iff sphere g b).mp (show line b q from fun l _ => c l)
  rw [agree sphere g b f k] at h
  exact ⟨_,_,h⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber
