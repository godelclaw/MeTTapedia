import MettapediaFourColor.LocalPolarRelay

/-! # Unlimited rank-preserving moves confined to one ball cannot finish -/
namespace FourColor.Augment.Local.Polar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {n : ℕ}

variable [DecidableRel (graph n).Adj] {M : SimpleGraph (V n)} {p : V n → F2}

theorem pinned (g : Geometry (graph n)) (s : State (graph n) M p) {b : Bool}
    (h : Fixed M b) (k : rank M ≤ 2) : M = (begins n).net := by
  have locked (i : ℕ) (a : i ≤ n) (l : Bool) (t : T) : Held M (pin n i l t) 0 := by
    cases b
    · have r := north g s h k a t
      cases l
      · exact r.1
      · exact r.2.1
    have r := south g s h k a t
    cases l
    · exact r.2.1
    · exact r.1
  have full (u : V n) (j : T) (a : start u = some j) : Held M u j := by
    rcases u with ⟨l,_|t⟩|⟨i,l,t⟩
    · contradiction
    · obtain rfl := Option.some.inj (show some (1 : T) = some j from a)
      cases l
      · exact (locked 0 (Nat.zero_le _) false t).symm
      have m := locked n le_rfl true t
      unfold Held at m
      rw [rport le_rfl] at m
      simpa [right] using! m.symm
    obtain rfl := Option.some.inj (show some (0 : T) = some j from a)
    simpa using locked _ (Nat.le_of_lt_succ i.isLt) l t
  ext u v
  constructor
  · intro e
    obtain ⟨i,rfl⟩ := (show ∃ i, port u i = v from s.sub e)
    apply ((begins n).uses u i).mpr
    cases a : start u with
    | some j => rw [port_inj u (s.unique e (full _ _ a))]
    | none =>
      rcases u with ⟨l,_|t⟩|⟨i,l,t⟩
      · have d : Held M (arm n l i) 0 := by cases l <;> exact e.symm
        exact (away s (full (arm n l i) 1 rfl) (by decide : (0 : T) ≠ 1) d).elim
      · contradiction
      · contradiction
  rintro ⟨j,a,rfl⟩
  exact full u j a

theorem hike (g : Geometry (graph n)) (x y : V n) :
    altitude x ≤ altitude y + (graph n).dist x y := by
  obtain ⟨w,e⟩ := (g.conn x y).exists_walk_length_eq_dist
  rw [← e]
  clear e
  induction w with
  | nil => simp
  | cons h _ ih => rw [Walk.length_cons]; have := near h; omega

theorem unchanged (g : Geometry (graph n)) {r : ℕ} (a : 2 * r < n + 2)
    (u : Actual (graph n)) (d : Leg (Radius (graph n) r) (origin n) u)
    (t : value u ≤ value (origin n)) : u.val.1 = (origin n).val.1 := by
  rw [origin_rank] at t
  obtain ⟨E,⟨c,l⟩,w⟩ := d
  have safe : ∃ b, ∀ j, r < (graph n).dist c (arm n b j) := by
    by_cases v : r + 1 < altitude c
    · refine ⟨false,fun j => ?_⟩
      have z := hike g c (arm n false j)
      change altitude c ≤ 1 + _ at z
      omega
    refine ⟨true,fun j => ?_⟩
    have z := hike g (arm n true j) c
    rw [dist_comm] at z
    change n+3 ≤ _ at z
    omega
  obtain ⟨b,h⟩ := safe
  have kept : ∀ j, Held u.val.1 (arm n b j) 1 := by
    intro j
    by_contra v
    exact (h j).not_ge (l _ _ (w _ _ (.inl
      ⟨((begins n).uses (arm n b j) 1).mpr rfl,v⟩))).1
  have f : Free u.val.1 (pole n b) := by
    intro x e
    obtain ⟨j,rfl⟩ := (show ∃ j, port (pole n b) j = x from u.property.sub e)
    exact away u.property (kept j) (i := 0) (by decide) (by cases b <;> exact e.symm)
  exact pinned g u.property ⟨f,kept⟩ t

theorem impossible (g : Geometry (graph n)) {r : ℕ} (a : 2 * r < n + 2)
    (u : Actual (graph n)) (d : NeutralPath (Radius (graph n) r) (origin n) u) :
    value u = 2 := by
  have m := NeutralPath.fixed (unchanged g a) d
  calc
    value u = value (origin n) := congrArg rank m
    _ = _ := origin_rank n

end
end FourColor.Augment.Local.Polar
