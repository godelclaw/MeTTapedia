import MettapediaFourColor.LocalPortRingList

/-!
# What can survive after naming one vertex?

A critical set with at least as many available colours as neighbours
is tight. After fixing one vertex, any remaining critical subset is
closed under all adjacencies except those to that vertex.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.EndPiece
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
local instance (V : Type) : DecidableEq V := Classical.typeDecidableEq V
variable {V : Type} {G : SimpleGraph V} {S T U C : Finset V}
  {L : V → Finset Ink} {x y z b : V} {c : Ink}

def Enough (G : SimpleGraph V) (S : Finset V) (L : V → Finset Ink) :=
  ∀ v ∈ S, (near G S v).card ≤ (L v).card

theorem smaller (ok : Enough G S L) (sub : T ⊆ S) : Enough G T L :=
  fun _ hi => (Finset.card_le_card (near_mono sub _)).trans (ok _ (sub hi))

theorem closed (ok : Enough G S L) (sub : T ⊆ S) (bad : Critical G T L)
    (hx : x ∈ T) (hy : y ∈ S) (e : G.Adj x y) : y ∈ T := by
  have eq := Finset.eq_of_subset_of_card_le (near_mono (G := G) sub x)
    ((ok _ (sub hx)).trans (bad.tight hx))
  exact (mem_near.mp (eq.symm ▸ (mem_near.mpr ⟨hy,e⟩) : y ∈ near G T x)).1

theorem deleting (ok : Enough G S L) (hx : x ∈ S) (c : Ink) :
    Enough G (S.erase x) (Ring.fix G L x c) := by
  intro v hv
  have lo := ok _ (Finset.mem_erase.mp hv).2
  have eq : near G (S.erase x) v = (near G S v).erase x := by
    ext z
    simp only [mem_near,Finset.mem_erase,and_assoc]
  rw [eq,Ring.fix]
  split
  · rw [Finset.card_erase_of_mem (mem_near.mpr ⟨hx,Adj.symm ‹G.Adj x v›⟩)]
    exact (Nat.sub_le_sub_right lo 1).trans (Finset.pred_card_le_card_erase)
  exact (Finset.card_le_card (Finset.erase_subset _ _)).trans lo

theorem avoids (ok : Enough G S L) (hx : x ∈ S)
    (e : G.Adj x y) (hc : c ∉ L y)
    (sub : T ⊆ S.erase x) (bad : Critical G T (Ring.fix G L x c)) : y ∉ T := by
  intro hy
  have lo := bad.tight hy
  rw [Ring.fix,ite_eq_left e,Finset.erase_eq_of_notMem hc] at lo
  have inc := sub.trans (Finset.erase_subset _ _)
  have eq := Finset.eq_of_subset_of_card_le (near_mono (G := G) inc y)
    ((ok _ (inc hy)).trans lo)
  have mem : x ∈ near G S y := mem_near.mpr ⟨hx,e.symm⟩
  rw [← eq] at mem
  exact Finset.notMem_erase x S (sub (mem_near.mp mem).1)

theorem touches (bad : Critical G S L) (hx : x ∈ S)
    (sub : T ⊆ S.erase x) (stuck : Critical G T (Ring.fix G L x c)) :
    ∃ v ∈ T, G.Adj x v := by
  by_contra! h
  obtain ⟨p,m,k⟩ := bad.small _ (sub.trans (Finset.erase_subset _ _))
    (fun eq => Finset.notMem_erase x S (sub (eq.symm ▸ hx)))
  exact stuck.bad ⟨p,fun v mv => by rw [Ring.fix,ite_eq_right (h v mv)]; exact m v mv,k⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.EndPiece
