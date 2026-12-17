import MettapediaFourColor.LocalCrownSpread

/-!
# Unbounded total change with sharp constant step sizes

For each number of sheets the same constructed completion works for
every maximum cut. A step bounds both edits and radius together.
The lower bounds forbid unlimited histories at smaller settings.
The radius bound on the final difference instead concerns one ball
containing the cumulative support of the repair.
-/
namespace FourColor.Augment.Local.Crown
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false

def peakStart {n : ℕ} {p : Space n → F2} (h : Peak (wheel n) p) : Actual (wheel n) :=
  now (base (h.stable (geometry (rotate n))))

theorem colour (n : ℕ) : TaitColorable (wheel n) := by
  classical
  let t := finalState (finRotate (n+1))
  refine Augment.terminal (hasCubicIncidentEdgeTriples_of_degree_eq_three
    (geometry (rotate n)).cubic) t.property ?_
  intro v m
  have pos : 0 < value t := Finset.card_pos.mpr
    ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩⟩
  exact pos.ne' (terminal _)

theorem exact_steps (n : ℕ) :
    IsMap (finRotate (n+1)) ∧
    CubicDualInternallySixConnected (wheel n) ∧
    Fintype.card (Space n) = 38 * (n+1) ∧ TaitColorable (wheel n) ∧
    (∃ p, Peak (wheel n) p) ∧
    ∃ b : Actual (wheel n), value b = 0 ∧
      ∀ p (h : Peak (wheel n) p), let a := peakStart h
      StrictPath (Both (wheel n) 3 2) a b ∧
      NeutralPath (Both (wheel n) 2 1) a b ∧
      Buffered (Both (wheel n) 1 1) 1 a b ∧
      ∀ v : Actual (wheel n), value v = 0 →
        size (a.val.1 \ v.val.1) = 4 * (n+1) ∧
        size (v.val.1 \ a.val.1) = 17 * (n+1) ∧
        (∀ k, Leg (Radius (wheel n) k) a v → n ≤ 2 * k) ∧
        ¬StrictPath (Width 2) a v ∧ ¬StrictPath (Radius (wheel n) 1) a v ∧
        ¬NeutralPath (Width 1) a v ∧ ¬Walk (Width 0) a v ∧ ¬Walk (Radius (wheel n) 0) a v := by
  refine ⟨⟨spherical (rotate n)⟩,six (rotate n),by simp [Space,X,mul_comm],colour n,
    ⟨initial,initial_peak _⟩,finalState _,terminal _,?_⟩
  intro p h a
  have e : a.val.1 = req (wheel n) p := rfl
  obtain ⟨r,s,t⟩ := schedules _ h e
  refine ⟨r,s,t,?_⟩
  intro v d
  obtain ⟨l,m⟩ := total _ (geometry (rotate n)) h e d
  rw [Fintype.card_fin] at l m
  exact ⟨l,m,fun _ => spread h e d,sharp _ (geometry (rotate n)) h e d⟩

end
end FourColor.Augment.Local.Crown
