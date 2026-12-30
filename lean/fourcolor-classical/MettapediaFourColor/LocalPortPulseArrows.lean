import MettapediaFourColor.LocalPortTallyMultiple

/-!
# Counting edges in a component, one dart per edge
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Pulse
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x i j : W} {p q : W → Ink}
  {a b c d e f : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)}
  {X : W → Prop} {C : Set W} {E : Finset G.Dart}

variable [Fintype W]

def arrows (G : SimpleGraph W) (x : W) :=
  Finset.univ.filter fun d : G.Dart =>
    d.fst ≠ x ∧ d.snd ≠ x ∧ Fintype.equivFin W d.fst < Fintype.equivFin W d.snd

theorem directed (G : SimpleGraph W) (x : W) :
    Orient G (· ≠ x) (arrows G x) where
  ends d h := ⟨(Finset.mem_filter.mp h).2.1,(Finset.mem_filter.mp h).2.2.1⟩
  total d h k := by
    rcases lt_or_gt_of_ne ((Fintype.equivFin W).injective.ne d.adj.ne) with e|e
    · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,k,e⟩)
    exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,h,e⟩)
  once d h k := lt_asymm (Finset.mem_filter.mp h).2.2.2 (Finset.mem_filter.mp k).2.2.2

omit [Fintype W] in
theorem equal_size {D : Finset G.Dart} (o : Orient G X E) (r : Orient G X D) :
    E.card = D.card := by
  let send (B : Finset G.Dart) (d : G.Dart) := if d ∈ B then d else d.symm
  have maps {U V : Finset G.Dart} (u : Orient G X U) (v : Orient G X V)
      (d : G.Dart) (h : d ∈ U) : send V d ∈ V ∧ send U (send V d) = d := by
    have m := u.ends d h
    rcases v.total d m.1 m.2 with k|k
    · simp [send,h,k]
    have no : d ∉ V := fun t => v.once _ t k
    simp [send,no,k,u.once d h]
  exact Finset.card_bij' (fun d _ => send D d) (fun d _ => send E d)
    (fun d h => (maps o r d h).1) (fun d h => (maps r o d h).1)
    (fun d h => (maps o r d h).2) (fun d h => (maps r o d h).2)

def inside (E : Finset G.Dart) (X : W → Prop) :=
  E.filter fun d => X d.fst ∧ X d.snd

omit [Fintype W] in
theorem part (o : Orient G (· ≠ x) E) (u : ¬ X x) :
    Orient G X (inside E X) where
  ends _ h := (Finset.mem_filter.mp h).2
  total d h k := by
    rcases o.total d (fun m => u (m ▸ h)) (fun m => u (m ▸ k)) with t|t
    · exact .inl (Finset.mem_filter.mpr ⟨t,h,k⟩)
    exact .inr (Finset.mem_filter.mpr ⟨t,k,h⟩)
  once _ h k := o.once _ (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp k).1

end
end FourColor.Augment.Local.Port.Vertex.Tally.Pulse
