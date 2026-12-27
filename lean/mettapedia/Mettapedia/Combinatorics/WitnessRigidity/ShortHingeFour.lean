import Mettapedia.Combinatorics.WitnessRigidity.ShortHingeProjection

/-!
# A four-point bound from two short triangles sharing a side
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ShortHinge
open SimpleGraph SimpleGraph.Walk
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y z u v : V} {g : ℕ}

noncomputable section

variable {k : ℕ}

theorem connect {r : G.Walk x y} {i j a b : ℕ}
    (hi : i ≤ j) (hj : j ≤ r.length)
    (hu : clip G k u (r.getVert i) ≤ a) (hv : clip G k v (r.getVert j) ≤ b) :
    clip G k u v + i ≤ a + b + j := by
  have ha := triangle G k u v (r.getVert i)
  have hb := triangle G k (r.getVert i) v (r.getVert j)
  rw [symm G k (r.getVert j) v] at hb
  have hs := segment k r hi hj
  omega

/-- Two local perimeter tests give the four-point inequality for the
shared side. The whole four-point configuration need not be a tree. -/
theorem four (hg : g ≤ G.egirth) (hk : 0 < k)
    (hx : x ≠ u) (hy : y ≠ u) (hx' : x ≠ v) (hy' : y ≠ v) (hne : x ≠ y)
    (h : clip G k x y + (clip G k x u + clip G k y u) < g)
    (hs : clip G k x y + (clip G k x u + clip G k y u) ≤ 2*k)
    (h' : clip G k x y + (clip G k x v + clip G k y v) < g)
    (hs' : clip G k x y + (clip G k x v + clip G k y v) ≤ 2*k) :
    clip G k x y + clip G k u v ≤
      max (clip G k x u + clip G k y v) (clip G k x v + clip G k y u) := by
  obtain ⟨r,hr,hl⟩ := tight hs hk hx hy
  obtain ⟨i,a,hi,ha,hb,hu⟩ := project hg hk hx hy hne h hs hr hl
  obtain ⟨j,b,hj,hc,hd,hv⟩ := project hg hk hx' hy' hne h' hs' hr hl
  rcases le_total i j with hij|hji
  · have := connect hij hj hu hv
    omega
  · have := connect hji hi hv hu
    rw [symm G k v u] at this
    omega

/-- Local geometry used by the five-site certificate. -/
structure Geometry (d : V → V → ℕ) : Prop where
  self : ∀ x, d x x = 0
  swap : ∀ x y, d x y = d y x
  bounds : ∀ x y, x ≠ y → 1 ≤ d x y ∧ d x y ≤ 4
  tri : ∀ x y z, d x y ≤ d x z + d y z
  even : ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
    d x y + (d x z + d y z) ≤ 8 → (d x y + (d x z + d y z)) % 2 = 0
  hinge : ∀ x y u v, x ≠ y → x ≠ u → y ≠ u → x ≠ v → y ≠ v →
    d x y + (d x u + d y u) ≤ 8 → d x y + (d x v + d y v) ≤ 8 →
    d x y + d u v ≤ max (d x u + d y v) (d x v + d y u)

theorem geometry (hg : 9 ≤ G.egirth) : Geometry (clip G 4) := by
  have h9 : (↑(9 : ℕ) : ℕ∞) ≤ G.egirth := by simpa using hg
  refine ⟨diagonal G 4,symm G 4,fun x y h =>
    ⟨positive G (by decide : 0 < 4) h,upper G 4 x y⟩,?_,?_,?_⟩
  · intro x y z
    rw [symm G 4 y z]
    exact triangle G 4 x y z
  · intro x y z hxy hx hy h
    exact parity h9 (by decide) hx hy hxy (by omega) h
  · intro x y u v hxy hx hy hx' hy' h h'
    exact four h9 (by decide) hx hy hx' hy' hxy (by omega) h (by omega) h'

end

end Mettapedia.Combinatorics.WitnessRigidity.ShortHinge
