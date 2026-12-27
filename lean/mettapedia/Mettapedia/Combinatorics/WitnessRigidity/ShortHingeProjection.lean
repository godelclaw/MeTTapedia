import Mettapedia.Combinatorics.WitnessRigidity.ShortHingeMetric

/-!
# Projection onto a geodesic in a short triangle
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ShortHinge
open SimpleGraph SimpleGraph.Walk
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y z u v : V} {g : ℕ}

noncomputable section

variable {k : ℕ}

theorem segment (k : ℕ) (r : G.Walk x y) {i j : ℕ} (h : i ≤ j) (hj : j ≤ r.length) :
    clip G k (r.getVert i) (r.getVert j) + i ≤ j := by
  induction j with
  | zero => simp [Nat.eq_zero_of_le_zero h,diagonal]
  | succ j ih =>
    rcases h.eq_or_lt with he|hl
    · simp [he,diagonal]
    have hb := ih (by omega) (by omega)
    have hc := triangle G k (r.getVert i) (r.getVert (j+1)) (r.getVert j)
    have he := le_length k (r.adj_getVert_succ (by omega : j < r.length)).toWalk
    rw [Adj.length_toWalk] at he
    omega

/-- The projections and branch lengths can be used without choosing
a tree for the whole instance. -/
theorem project (hg : g ≤ G.egirth) (hk : 0 < k)
    (hx : x ≠ z) (hy : y ≠ z) (hne : x ≠ y)
    (h : clip G k x y + (clip G k x z + clip G k y z) < g)
    (hs : clip G k x y + (clip G k x z + clip G k y z) ≤ 2*k)
    {r : G.Walk x y} (hr : r.IsPath) (hl : r.length = clip G k x y) :
    ∃ i a : ℕ, i ≤ r.length ∧ clip G k x z = i + a ∧
      clip G k y z + i = r.length + a ∧ clip G k z (r.getVert i) ≤ a := by
  obtain ⟨p,hp,ep⟩ := tight (G := G) (x := z) (y := x) (z := y)
    (by rw [symm G k z x,symm G k z y]; omega) hk hy.symm hne
  obtain ⟨q,hq,eq⟩ := tight (G := G) (x := z) (y := y) (z := x)
    (by rw [symm G k z x,symm G k z y,symm G k y x]; omega) hk hx.symm hne.symm
  rw [symm G k z x] at ep
  rw [symm G k z y] at eq
  obtain ⟨i,s,hi,hp',hq'⟩ := branch hg hp hq hr (by omega)
  exact ⟨i,s.length,hi,ep.symm.trans hp',by omega,le_length k s⟩

theorem parity (hg : g ≤ G.egirth) (hk : 0 < k)
    (hx : x ≠ z) (hy : y ≠ z) (hne : x ≠ y)
    (h : clip G k x y + (clip G k x z + clip G k y z) < g)
    (hs : clip G k x y + (clip G k x z + clip G k y z) ≤ 2*k) :
    (clip G k x y + (clip G k x z + clip G k y z)) % 2 = 0 := by
  obtain ⟨r,hr,hl⟩ := tight hs hk hx hy
  obtain ⟨i,a,hi,ha,hb,_⟩ := project hg hk hx hy hne h hs hr hl
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ShortHinge
