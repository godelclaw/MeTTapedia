import MettapediaFourColor.LocalPortPulseInversion

/-!
# Changing the inversion count by a component exchange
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

theorem vertex_difference (m : Names a b c d)
    (pair : (e = a ∧ f = c) ∨ (e = b ∧ f = d)) (h : C ∈ pieces G (sites x p e f)) :
    ((vertices (fun i => i ≠ x ∧ mark a b c (p i))).card +
      (vertices (fun i => i ≠ x ∧ mark a b c (trade p e f C i))).card) % 2 = size C % 2 := by
  unfold size vertices
  refine @exclusive _ _ _ _ _ (fun _ => Classical.propDecidable _)
    (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _) ?_
  intro i _
  by_cases k : i ∈ C
  · have s := (locate h k).1
    simp [trade,k,s.1,change_mark m pair s.2]
  simp [trade,k]

theorem beyond (h : C ∈ pieces G (sites x p e f))
    (v : i ∈ C) (k : j ∉ C) (ij : G.Adj i j) (off : j ≠ x) :
    p j ≠ e ∧ p j ≠ f := by
  have n : ¬ (p j = e ∨ p j = f) := by
    intro w
    have r := locate h v
    have s : sites x p e f j := ⟨off,w⟩
    apply k
    rw [← r.2]
    exact (member r.1).mpr ⟨s,(same ij r.1 s).symm⟩
  exact not_or.mp n

theorem edge_difference (m : Names a b c d) (o : Orient G (· ≠ x) E)
    (ok : Vertex.Proper (holeAt G x) p)
    (pair : (e = a ∧ f = c) ∨ (e = b ∧ f = d)) (h : C ∈ pieces G (sites x p e f)) :
    ((E.filter (front a b c p)).card +
      (E.filter (front a b c (trade p e f C))).card) % 2 = sides E C % 2 := by
  unfold sides inside
  apply exclusive
  intro u hu
  obtain ⟨i,j⟩ := o.ends u hu
  have g := paired m pair
  unfold front trade
  by_cases y : u.fst ∈ C
  · rw [ite_eq_left y]
    have s := (locate h y).1.2
    by_cases w : u.snd ∈ C
    · simp only [y,w,true_and,true_iff,ite_true]
      have ne := ok (show (holeAt G x).Adj u.fst u.snd from ⟨i,j,u.adj⟩)
      rcases s with r|r <;> rcases (locate h w).1.2 with v|v
      all_goals first
        | exact (ne (r.trans v.symm)).elim
        | rw [r,v,Equiv.swap_apply_left,Equiv.swap_apply_right]; omega
    obtain ⟨v,k⟩ := beyond h y w u.adj j
    simp only [w,ite_false,and_false,false_iff,not_not]
    exact (same_side m pair s v k).2
  rw [ite_eq_right y]
  by_cases w : u.snd ∈ C
  · obtain ⟨v,k⟩ := beyond h w y u.adj.symm i
    simp only [y,w,ite_true,false_and,false_iff,not_not]
    exact (same_side m pair (locate h w).1.2 v k).1
  simp [y,w]

/-- Adjacent ranks make all comparisons crossing the boundary invariant.
Every internal edge and every selected vertex changes one summand. -/
theorem exchanged (m : Names a b c d) (o : Orient G (· ≠ x) E)
    (ok : Vertex.Proper (holeAt G x) p)
    (pair : (e = a ∧ f = c) ∨ (e = b ∧ f = d)) (h : C ∈ pieces G (sites x p e f)) :
    (score E x p a b c + score E x (trade p e f C) a b c) % 2 =
      (size C + sides E C) % 2 := by
  have v := vertex_difference m pair h
  have k := edge_difference m o ok pair h
  unfold score
  omega


end
end FourColor.Augment.Local.Port.Vertex.Tally.Pulse
