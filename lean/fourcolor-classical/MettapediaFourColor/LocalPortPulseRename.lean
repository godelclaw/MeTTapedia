import MettapediaFourColor.LocalPortPulseClock

/-!
# The clock ignores colour names and the isolated site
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

def Alike (x : W) (p q : W → Ink) :=
  ∃ r : Equiv.Perm Ink, ∀ i, i ≠ x → q i = r (p i)

omit [Fintype W] in
theorem aligned {r : Equiv.Perm Ink} (h : ∀ i, i ≠ x → q i = r (p i))
    (k : Ring G x z) (m : Readout p z a b c d) :
    Readout q z (r a) (r b) (r c) (r d) := by
  refine ⟨key_names m.toNames r,?_,?_,?_,?_,?_⟩
  all_goals rw [h _ (k.center _).ne.symm]
  all_goals first | rw [m.first] | rw [m.gap] | rw [m.second] | rw [m.left] | rw [m.right]

theorem same_tick (o : Orient G (· ≠ x) E) {r : Equiv.Perm Ink}
    (h : ∀ i, i ≠ x → q i = r (p i)) (k : Fin 5) (a b c : Ink) :
    tick E x q k (r a) (r b) (r c) = tick E x p k a b c := by
  have eq : q = change x r (q x) p := by
    funext j
    by_cases v : j = x
    · simp [v,change]
    simp [change,v,h _ v]
  have sg : sign G x q (r a) = sign G x p a := by
    conv_lhs => rw [eq,change_sign]
  have v : vertices (fun i => i ≠ x ∧ mark (r a) (r b) (r c) (q i)) =
      vertices (fun i => i ≠ x ∧ mark a b c (p i)) := by
    ext i
    by_cases u : i = x
    · simp [vertices,u]
    simp [vertices,u,mark,rank,h _ u]
  have cmp : E.filter (front (r a) (r b) (r c) q) = E.filter (front a b c p) := by
    refine Finset.filter_congr fun t ht => ?_
    have u := o.ends t ht
    simp [front,rank,h _ u.1,h _ u.2]
  unfold tick score
  rw [sg,v,cmp]

theorem alike_at (k : Ring G x z) (o : Orient G (· ≠ x) E)
    (h : Alike x p q) {t : ℕ} (u : At E x z p t) : At E x z q t := by
  obtain ⟨i,a,b,c,d,m,rfl⟩ := u
  obtain ⟨r,h⟩ := h
  exact ⟨i,_,_,_,_,aligned h (k.start i) m,same_tick o h i a b c⟩


end
end FourColor.Augment.Local.Port.Vertex.Tally.Pulse
