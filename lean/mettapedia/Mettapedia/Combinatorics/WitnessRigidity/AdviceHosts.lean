import Mettapedia.Combinatorics.WitnessRigidity.AdviceDecay

/-!
# One distribution simultaneously hard for all small sound programs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead SkipLoad SkipHosts
open scoped Classical

noncomputable section

variable {C : Type*} [Fintype C] {k b : ℕ}

/-- No hypothesis on acceptance probability or on the behavior of the
program outside the cheap accepting event, except for soundness. -/
structure Resistant (D : ℕ) {I : Type} [Fintype I] (G : I → I → Prop)
    (μ : Bits I → ℝ) : Prop extends Distribution μ where
  legal : ∀ ⦃x⦄, μ x ≠ 0 → Legal G x
  small : ∀ (Q : Type) [Fintype Q] (M : Machine I Q), Fintype.card Q ≤ 2^(Fintype.card I/D) →
    SoundRun G M → bulk μ (fun x => Replication.Within M x (Fintype.card I / 95)) ≤
      Real.exp (-(Fintype.card I : ℝ) / D)

theorem resistant {I : Type} [Fintype I] [Nonempty I]
    {G : I → I → Prop} {side : I → Bool} {paint : I × I → C}
    (hg : Host G side paint k) (hr : Rich G)
    (hb : Fintype.card I < b*k) (hn : scale b (Fintype.card C) ^ 2 ≤ Fintype.card I) :
    Resistant (scale b (Fintype.card C)) G (target G) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (by intro h; simp [h] at hb)
  refine ⟨target_law hg hk hr,fun _ => fun hx => (target_support hg.sym hg.across hx).1,?_⟩
  intro Q _ M hq hs
  have : Nonempty Q := ⟨M.start⟩
  exact (conditional_bound hg hk hr hb hs (fun _ _ _ hp => hp)).trans
    (decay hn Fintype.card_pos hq)

/-- The input distribution depends on the graph alone. -/
theorem all_large :
    ∃ D : ℕ, 0 < D ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∃ G : Vertex (Fin m) → Vertex (Fin m) → Prop,
        (∀ i, ¬ G i i) ∧ (∀ i j, G i j → G j i) ∧ Across G color ∧
        (∀ i, (nb G i).card ≤ 100) ∧ Resistant D G (target G) := by
  obtain ⟨b,_,m₀,hm₀⟩ := Replication.family
  let D := scale b (Fintype.card Dye)
  refine ⟨D,scale_pos _ _,m₀+D^2+1,?_⟩
  intro m hm
  have : NeZero m := ⟨by omega⟩
  obtain ⟨G,paint,k,h,hg,hk,_⟩ := hm₀ m (by omega)
  refine ⟨G,fun i hi => h.across _ _ hi rfl,h.sym,h.across,h.degree,?_⟩
  apply resistant (b := b) h hg
  · simpa only [Vertex,Fintype.card_sum,Fintype.card_fin] using hk
  · rw [show Fintype.card (Vertex (Fin m)) = m+m by simp [Vertex]]
    exact (Nat.le_add_left (D^2) m₀).trans ((Nat.le_succ _).trans
      (hm.trans (Nat.le_add_right _ _)))

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
