import Mettapedia.Combinatorics.WitnessRigidity.ShortHingePaths

/-!
# Metric observations with a finite horizon, also on disconnected graphs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ShortHinge
open SimpleGraph SimpleGraph.Walk
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y z u v : V} {g : ℕ}

noncomputable section

variable {k : ℕ}

def clip (G : SimpleGraph V) (k : ℕ) (u v : V) :=
  if G.Reachable u v then min k (G.dist u v) else k

theorem upper (G : SimpleGraph V) (k : ℕ) (x y : V) : clip G k x y ≤ k := by
  unfold clip
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem diagonal (G : SimpleGraph V) (k : ℕ) (x : V) : clip G k x x = 0 := by
  simp [clip]

theorem symm (G : SimpleGraph V) (k : ℕ) (x y : V) : clip G k x y = clip G k y x := by
  unfold clip
  rw [dist_comm,show G.Reachable x y ↔ G.Reachable y x from ⟨Reachable.symm,Reachable.symm⟩]

theorem positive (G : SimpleGraph V) (hk : 0 < k) (hne : x ≠ y) : 0 < clip G k x y := by
  unfold clip
  split
  · next h => exact lt_min hk (Nat.pos_of_ne_zero (mt h.dist_eq_zero_iff.mp hne))
  · exact hk

theorem one (G : SimpleGraph V) (hk : 1 < k) : clip G k x y = 1 ↔ G.Adj x y := by
  constructor
  · intro h
    apply dist_eq_one_iff_adj.mp
    unfold clip at h
    split at h <;> omega
  · intro h
    simp [clip,h.reachable,dist_eq_one_iff_adj.mpr h,hk.le]

theorem le_length {G : SimpleGraph V} (k : ℕ) (p : G.Walk x y) :
    clip G k x y ≤ p.length := by
  rw [clip,ite_eq_left p.reachable]
  exact (min_le_right _ _).trans (dist_le p)

theorem exact_path (h : clip G k x y < k) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length = clip G k x y := by
  have hs := h
  unfold clip at hs
  split at hs
  · next hr =>
    obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
    refine ⟨p,p.isPath_of_length_eq_dist hp,?_⟩
    rw [clip,ite_eq_left hr]
    omega
  · exact (lt_irrefl _ hs).elim

theorem triangle (G : SimpleGraph V) (k : ℕ) (x y z : V) :
    clip G k x y ≤ clip G k x z + clip G k z y := by
  have hu := upper G k x y
  by_cases ha : clip G k x z < k
  · by_cases hb : clip G k z y < k
    · obtain ⟨p,_,hp⟩ := exact_path ha
      obtain ⟨q,_,hq⟩ := exact_path hb
      simpa only [length_append,hp,hq] using le_length k (p.append q)
    · omega
  · omega

/-- At the horizon the length is still exact if a detour certifies the upper bound. -/
theorem tight (h : clip G k x y + (clip G k x z + clip G k y z) ≤ 2*k)
    (hk : 0 < k) (nz : x ≠ z) (ny : y ≠ z) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length = clip G k x y := by
  by_cases hs : clip G k x y < k
  · exact exact_path hs
  have h₁ := positive G hk nz
  have h₂ := positive G hk ny
  obtain ⟨p,_,hp⟩ := exact_path (show clip G k x z < k by omega)
  obtain ⟨q,_,hq⟩ := exact_path (show clip G k y z < k by omega)
  have w := p.append q.reverse
  have hw := dist_le (p.append q.reverse)
  rw [length_append,length_reverse,hp,hq] at hw
  obtain ⟨r,hr⟩ := w.reachable.exists_walk_length_eq_dist
  have hu := le_length k r
  exact ⟨r,r.isPath_of_length_eq_dist hr,by omega⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ShortHinge
