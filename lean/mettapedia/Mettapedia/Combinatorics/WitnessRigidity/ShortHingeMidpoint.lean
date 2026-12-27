import Mettapedia.Combinatorics.WitnessRigidity.ShortHingeSquare

/-!
# A midpoint exclusion for four marked vertices at girth nine
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ShortHinge
open SimpleGraph SimpleGraph.Walk
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y z u v : V} {g : ℕ}

noncomputable section

/-- The extra observation that separates the two classes of quadruples.
At distance three from both ends of a two-edge path one is exactly two
edges away from its midpoint. -/
theorem midpoint (hg : 9 ≤ G.egirth) (hxy : clip G 4 x y = 2)
    (hx : clip G 4 x z = 3) (hy : clip G 4 y z = 3)
    {r : G.Walk x y} (hr : r.IsPath) (hl : r.length = clip G 4 x y) :
    clip G 4 z (r.getVert 1) = 2 := by
  have h9 : (↑(9 : ℕ) : ℕ∞) ≤ G.egirth := by simpa using hg
  have e : x ≠ y := by rintro rfl; simp [diagonal] at hxy
  have ez : x ≠ z := by rintro rfl; simp [diagonal] at hx
  have ey : y ≠ z := by rintro rfl; simp [diagonal] at hy
  obtain ⟨i,a,hi,hu,hv,hd⟩ := project h9 (by decide : 0 < 4)
    ez ey e (by omega) (by omega) hr hl
  have hs : clip G 4 x (r.getVert i) ≤ i := by
    simpa using segment 4 r (Nat.zero_le i) hi
  have ht := triangle G 4 x z (r.getVert i)
  rw [symm G 4 (r.getVert i) z] at ht
  have h : i = 1 := by omega
  rw [← h]
  omega

theorem excluded (hg : 9 ≤ G.egirth) (hxy : clip G 4 x y = 2)
    (hx : clip G 4 x u = 3) (hy : clip G 4 y u = 3)
    (hx' : clip G 4 x v = 3) (hy' : clip G 4 y v = 3) :
    clip G 4 u v ≠ 3 := by
  obtain ⟨r,hr,hl⟩ := exact_path (show clip G 4 x y < 4 by omega)
  have hu := midpoint hg hxy hx hy hr hl
  have hv := midpoint hg hxy hx' hy' hr hl
  have ne {i j : V} (h : clip G 4 i j ≠ 0) : i ≠ j := by
    rintro rfl
    exact h (diagonal G 4 i)
  intro h
  have := (geometry hg).even u v (r.getVert 1) (ne (by omega))
    (ne (by omega)) (ne (by omega)) (by omega)
  omega

structure Nine (d : V → V → ℕ) : Prop extends Geometry d where
  midpoint_rule : ∀ x y u v, d x y = 2 → d x u = 3 → d y u = 3 →
    d x v = 3 → d y v = 3 → d u v ≠ 3

theorem nine (hg : 9 ≤ G.egirth) : Nine (clip G 4) :=
  ⟨geometry hg,fun _ _ _ _ => excluded hg⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ShortHinge
