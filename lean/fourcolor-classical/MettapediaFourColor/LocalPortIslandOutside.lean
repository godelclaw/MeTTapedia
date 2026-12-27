import MettapediaFourColor.LocalPortEndGain

/-!
# Removing edges with two precoloured ends

These edges can be restored exactly when the precolouring is proper
on them. If all triangles are pinned, every square has a chord, the outside graph has girth at
least five. This permits the same list-colouring theorem to be used.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Islands
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open LowFaces EndPiece
variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {H : V → Prop} {x y z a b c : V} {t : V → Fin 3}

def outside (G : SimpleGraph V) (H : V → Prop) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ ¬ (H i ∧ H j)
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun w => h.2 w.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

structure Shape (G : SimpleGraph V) (H : V → Prop) : Prop where
  triangle : ∀ ⦃i j k⦄, G.Adj i j → G.Adj i k → G.Adj j k → H i
  diagonal : ∀ ⦃i j k w⦄, G.Adj i j → G.Adj j k → G.Adj k w → G.Adj w i →
    i ≠ k → j ≠ w → G.Adj i k ∨ G.Adj j w
  unique : ∀ ⦃v i j⦄, ¬ H v → H i → H j → G.Adj v i → G.Adj v j → i = j

omit [Fintype V] in
theorem absent (p : Shape G H)
    (xy : (outside G H).Adj x y) (yz : (outside G H).Adj y z)
    : ¬ G.Adj x z := by
  intro e
  exact xy.2 ⟨p.triangle xy.1 e yz.1,p.triangle xy.1.symm yz.1 e⟩

omit [Fintype V] in
theorem clear (p : Shape G H) : ShortFree (outside G H) := by
  constructor
  · intro i j k ij ik jk
    exact absent p ij jk ik.1
  intro i j k w a b c d u v
  exact (p.diagonal a.1 b.1 c.1 d.1 u v).elim (absent p a b) (absent p b c)

theorem low_degree (s : Small G H) : Small (outside G H) H := by
  classical
  intro i hi
  rw [← card_neighborFinset_eq_degree]
  have sub : (outside G H).neighborFinset i ⊆ G.neighborFinset i :=
    fun _ m => (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp m).1
  exact (Finset.card_le_card sub).trans
    ((card_neighborFinset_eq_degree _ _).trans_le (s _ hi))

omit [Fintype V] in
theorem transport (p : EndPiece.Pins G H t) :
    EndPiece.Extends (outside G H) H t ↔ EndPiece.Extends G H t := by
  constructor
  · rintro ⟨q,m⟩
    refine ⟨SimpleGraph.Coloring.mk q ?_,m⟩
    intro i j e
    by_cases h : H i ∧ H j
    · rw [m _ h.1,m _ h.2]
      exact p.valid h.1 h.2 e
    exact q.valid ⟨e,h⟩
  rintro ⟨q,m⟩
  exact ⟨SimpleGraph.Coloring.mk q (fun e => q.valid e.1),m⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Islands
