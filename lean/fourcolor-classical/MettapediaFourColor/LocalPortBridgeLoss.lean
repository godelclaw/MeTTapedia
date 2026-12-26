import MettapediaFourColor.LocalPortBridgePartner

/-!
# Where an odd circuit can occur after an exchange

Follow the starting matching containing bc. Both xy and bc are restored
by insertion and neither cut edge belongs to this matching. Thus every
edge it loses must have disappeared on the exchange itself. Each odd
circuit must have one of those losses leading to a different circuit.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation Barrier
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} {K A B C L F H : SimpleGraph V} {w : Fin 6 ↪ V}
  {S T : V → Prop} {x y i j k : V}

theorem middle (p : Partner K F H (w 0) (w 5)) (h : (diff F H).Adj (w 2) (w 3)) :
    ∃ J, Local.Full K J ∧ J.Adj (w 0) (w 5) ∧ J.Adj (w 2) (w 3) ∧
      ∀ ⦃i j⦄, J.Adj i j → i ≠ w 0 → i ≠ w 5 → (diff F H).Adj i j := by
  rcases h with l|r
  · exact ⟨F,p.first,p.mark.1,l.1,fun _ _ e => endpoints p (.inl e)⟩
  exact ⟨H,p.second,p.mark.2,r.1,fun _ _ e => endpoints p (.inr e)⟩

theorem keep (C : SimpleGraph V) (w : Fin 6 ↪ V) :
    (join C w).Adj (w 0) (w 5) ∧ (join C w).Adj (w 2) (w 3) := by
  constructor
  · apply Adj.symm
    exact .inr ((map_adj _ _ _ _).mpr ⟨5,0,by decide,rfl,rfl⟩)
  exact .inr ((map_adj _ _ _ _).mpr ⟨2,3,by decide,rfl,rfl⟩)

theorem lost (m : Local.Full K F) (xy : F.Adj (w 0) (w 5)) (bc : F.Adj (w 2) (w 3))
    (old : ∀ ⦃i j⦄, F.Adj i j → i ≠ w 0 → i ≠ w 5 → A.Adj i j) :
    (F \ join C w) ≤ A \ C := by
  intro i j e
  obtain ⟨f,n⟩ := e
  refine ⟨old f ?_ ?_,fun c => n (.inl ⟨c,?_⟩)⟩
  · rintro rfl
    exact n ((m.unique xy f) ▸ (keep C w).1)
  · rintro rfl
    exact n ((m.unique xy.symm f) ▸ (keep C w).1.symm)
  intro t
  obtain ⟨k,l,⟨_,u⟩,rfl,rfl⟩ := (map_adj _ _ _ _).mp t
  rcases u with ((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩))
  · exact neq w (by decide) (m.unique f.symm bc)
  · exact neq w (by decide) (m.unique f bc.symm)
  · exact neq w (by decide) (m.unique f bc)
  exact neq w (by decide) (m.unique f.symm bc.symm)

variable [Fintype V]

theorem crosses (m : Local.Full K F) (odd : ¬ EvenAt L i) :
    ∃ j k, L.Reachable i j ∧ ¬ L.Reachable i k ∧ (F \ L).Adj j k := by
  by_contra no
  apply odd
  apply even_of_pair m.toPairingChange
  intro j r
  obtain ⟨k,e⟩ := m.hit j
  refine ⟨k,e,?_⟩
  by_contra h
  exact no ⟨j,k,r,h,e,fun a => h (r.trans a.reachable)⟩

def Links (A C L F : SimpleGraph V) :=
  ∀ i, ¬ EvenAt L i → ∃ j k, L.Reachable i j ∧ ¬ L.Reachable i k ∧
    F.Adj j k ∧ (A \ C).Adj j k

theorem links (m : Local.Full K F) (sub : (F \ L) ≤ A \ C) : Links A C L F := by
  intro i odd
  obtain ⟨j,k,r,n,e⟩ := crosses m odd
  exact ⟨j,k,r,n,e.1,sub e⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
