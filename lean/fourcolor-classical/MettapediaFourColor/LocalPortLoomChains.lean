import MettapediaFourColor.LocalPortLoomDynamics

/-!
# Exact preservation of two-colour components
-/
namespace FourColor.Augment.Local.Port.Vertex.Loom
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V I : Type} {F : Frame V I} {n : I → ℕ} {S : (V → Ink) → Prop}
  {H : SimpleGraph V} {p q : V → Ink} {s : Ink} {x y : V}

theorem flip_phase (ok : Vertex.Proper H p) (nz : s ≠ 0) (v : V) :
    Phase H p (Vertex.flip H p s v) s := by
  refine ⟨nz, Vertex.flip_proper ok, fun u => ?_⟩
  unfold Vertex.flip
  split
  · exact .inr rfl
  · exact .inl rfl

/-- Two sites are tied exactly when every proper shift treats both alike. -/
theorem tied_iff (ok : Vertex.Proper H p) (nz : s ≠ 0) :
    (Vertex.chains H p s).Reachable x y ↔
      ∀ u, Phase H p u s → diff p u x = diff p u y := by
  refine ⟨fun path _ step => step.constant ok path, fun all => ?_⟩
  by_contra sep
  have t := all _ (flip_phase ok nz x)
  have here : (Vertex.chains H p s).Reachable x x := .rfl
  simp only [diff, Vertex.flip, ite_eq_left here, ite_eq_right sep] at t
  exact nz ((show ∀ a b c : Ink, a + (a + c) = b + b → c = 0 by decide +kernel) _ _ _ t)

/-- Connectivity is pulled back exactly, also between vertices in
different inserted strips sharing a pole. -/
theorem Closed.chains (c : Closed F S) (h : S p) (nz : s ≠ 0) (u v : Site V n) :
    (Vertex.chains (F.long n) (p ∘ F.fold n) s).Reachable u v ↔
      (Vertex.chains F.short p s).Reachable (F.fold n u) (F.fold n v) := by
  rw [tied_iff (c.extend h n).proper nz, tied_iff (c.start h).proper nz]
  constructor
  · intro test r e
    exact test _ (c.up h n e)
  · intro test r e
    obtain ⟨a, _, b⟩ := c.down h e
    rw [b]
    exact test _ a

theorem Closed.flip (c : Closed F S) (h : S p) (nz : s ≠ 0) (u : Site V n) :
    Vertex.flip (F.long n) (p ∘ F.fold n) s u =
      Vertex.flip F.short p s (F.fold n u) ∘ F.fold n := by
  funext v
  have g := c.chains h nz u v
  simp only [Vertex.flip, Function.comp_apply]
  split_ifs with a b b
  · rfl
  · exact (b (g.mp a)).elim
  · exact (a (g.mpr b)).elim
  · rfl

/-- One step downstairs really is one step upstairs. -/
theorem Closed.step (c : Closed F S) (h : S p) {r : Site V n → Ink} :
    Vertex.Step (F.long n) (p ∘ F.fold n) r ↔
    Vertex.Step F.short p (r ∘ Sum.inl) ∧ r = (r ∘ Sum.inl) ∘ F.fold n := by
  constructor
  · rintro ⟨a,nz,u,rfl⟩
    rw [c.flip h nz]
    exact ⟨⟨a,nz,_,rfl⟩,rfl⟩
  · rintro ⟨⟨a,nz,u,e⟩,rep⟩
    exact ⟨a,nz,.inl u,by rw [c.flip h nz]; exact rep.trans (congrArg (· ∘ F.fold n) e)⟩

end
end FourColor.Augment.Local.Port.Vertex.Loom
