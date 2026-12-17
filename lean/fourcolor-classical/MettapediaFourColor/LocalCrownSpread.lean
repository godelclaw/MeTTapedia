import MettapediaFourColor.LocalCrownSphere
import MettapediaFourColor.LocalCrownEndpoint

/-!
# Every sheet must change

If three particular initial pairs survive on a sheet, vertices 27
and 32 both need vertex 33. This is impossible even with arbitrary
choices everywhere else. Hence the final difference reaches every
sheet. One ball containing that difference has radius at least half
the circumference, rounded down.
-/
namespace FourColor.Augment.Local.Crown
open SimpleGraph Mettapedia.GraphTheory.FourColor
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {I : Type} [Fintype I] (σ : Equiv.Perm I)
  {q : I × X → F2} {a b : Actual (graph σ)}

theorem touches (p : Peak (graph σ) q) (e : a.val.1 = req (graph σ) q)
    (t : value b = 0) (i : I) :
    ∃ x y, a.val.1.Adj (i,x) (i,y) ∧ ¬b.val.1.Adj (i,x) (i,y) := by
  classical
  by_contra! h
  rw [e,unique σ p] at h
  have keep (x y : X) (m : (x,y) ∈ forcedPairs) : b.val.1.Adj (i,x) (i,y) := by
    have d := (start_table _ _).mpr (.inl m)
    have w : ∀ u ∈ forcedPairs, ¬across u.1 u.2 ∧ ¬across u.2 u.1 := by decide +kernel
    exact h x y ⟨local_adj σ i ⟨d.1,w _ m⟩,d.2⟩
  have h₁ := keep 11 19 (by decide)
  have h₂ := keep 25 26 (by decide)
  have h₃ := keep 36 37 (by decide)
  have partner (x : X) : ∃ j, b.val.1.Adj (i,x) (tip σ (i,x) j) := by
    have n : ¬Free b.val.1 (i,x) := fun f => Nat.ne_of_gt
      (show 0 < value b from Finset.card_pos.mpr
        ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f⟩⟩) t
    obtain ⟨v,u⟩ := not_forall_not.mp n
    obtain ⟨j,rfl⟩ := tips (b.property.sub u)
    exact ⟨j,u⟩
  have tips_in (x : X) (j : Fin 3) (y : X) (r : port x j = y ∧ localEdge x y) :
      tip σ (i,x) j = (i,y) := by
    simp [tip,jump,r.1,r.2.2.1,r.2.2.2]
  have left : b.val.1.Adj (i,27) (i,33) := by
    obtain ⟨j,m⟩ := partner 27
    have v : ∀ k, port 27 k = ![33,26,19] k ∧ localEdge 27 (![33,26,19] k) :=
      by decide +kernel
    rw [tips_in _ _ _ (v j)] at m
    fin_cases j
    · exact m
    · exact (show (27 : X) ≠ 25 by decide) (congrArg Prod.snd
        (b.property.unique m.symm h₂.symm)) |>.elim
    · exact (show (27 : X) ≠ 11 by decide) (congrArg Prod.snd
        (b.property.unique m.symm h₁.symm)) |>.elim
  obtain ⟨j,m⟩ := partner 32
  have v : ∀ k, port 32 k = ![33,36,25] k ∧ localEdge 32 (![33,36,25] k) :=
    by decide +kernel
  rw [tips_in _ _ _ (v j)] at m
  fin_cases j
  · exact (show (32 : X) ≠ 27 by decide) (congrArg Prod.snd (b.property.unique m.symm left.symm))
  · exact (show (32 : X) ≠ 37 by decide) (congrArg Prod.snd (b.property.unique m.symm h₃))
  · exact (show (32 : X) ≠ 26 by decide) (congrArg Prod.snd (b.property.unique m.symm h₂))

variable {n : ℕ}
abbrev Space (n : ℕ) := Fin (n + 1) × X
abbrev wheel (n : ℕ) := graph (finRotate (n+1))

def away (i j : Fin (n + 1)) :=
  min (j-i).val (n+1-(j-i).val)

private theorem next_bound (i j : Fin (n + 1)) :
    away i (j+1) ≤ away i j + 1 ∧ away i j ≤ away i (j+1) + 1 := by
  unfold away
  rw [add_sub_right_comm,Fin.val_add_one]
  split
  · rename_i h
    rw [h,Fin.val_last]
    omega
  omega

private theorem adjacent {x y : Space n} (i : Fin (n + 1)) (h : (wheel n).Adj x y) :
    away i y.1 ≤ away i x.1 + 1 := by
  have e : jump (finRotate (n+1)) x.2 y.2 x.1 = y.1 := h.2
  unfold jump at e
  split at e
  · rw [← e,finRotate_apply]
    exact (next_bound _ _).1
  split at e
  · have d : x.1 = y.1 + 1 :=
      ((Equiv.symm_apply_eq _).mp e).trans (finRotate_apply _)
    rw [d]
    exact (next_bound _ _).2
  rw [← e]
  exact Nat.le_succ _

theorem travel (x y : Space n) : away x.1 y.1 ≤ (wheel n).dist x y := by
  have step {u v : Space n} (w : (wheel n).Walk u v) :
      away x.1 v.1 ≤ away x.1 u.1 + w.length := by
    induction w with
    | nil => simp
    | cons h _ ih => rw [SimpleGraph.Walk.length_cons]; have := adjacent x.1 h; omega
  obtain ⟨w,h⟩ := (connected (rotate n) x y).exists_walk_length_eq_dist
  rw [← h]
  simpa [away] using step w

theorem spread {p : Space n → F2} {u v : Actual (wheel n)} {k : ℕ}
    (h : Peak (wheel n) p) (e : u.val.1 = req (wheel n) p) (t : value v = 0)
    (r : Leg (Radius (wheel n) k) u v) : n ≤ 2 * k := by
  obtain ⟨E,⟨c,l⟩,m⟩ := r
  let d : Fin (n + 1) := ⟨(n+1)/2,by omega⟩
  obtain ⟨x,y,a,b⟩ := touches _ h e t (c.1+d)
  have z := (travel c (c.1+d,x)).trans (l _ _ (m _ _ (.inl ⟨a,b⟩))).1
  change away c.1 (c.1+d) ≤ k at z
  unfold away at z
  rw [add_sub_cancel_left] at z
  dsimp only [d] at z
  omega

end FourColor.Augment.Local.Crown
