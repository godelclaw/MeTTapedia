import MettapediaFourColor.LocalPortEndExtract

/-!
# Where loss of a third colour must concentrate

An ordinary three-colouring of the region rules out any end piece
with three or more names. A list failure needs either three consecutive
tight vertices with identical pairs, or a triangle through two such
vertices. Tightness is measured in the original region.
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

def Run (G : SimpleGraph V) (S : Finset V) (L : V → Finset Ink) :=
  ∃ i j k, Crowded G S L i ∧ Crowded G S L j ∧ L i = L j ∧
    i ≠ k ∧ G.Adj i j ∧ G.Adj j k ∧ k ∈ S ∧
    ((Crowded G S L k ∧ L j = L k) ∨ G.Adj i k)

theorem constant_palette (col : V → Fin 3)
    (valid : ∀ ⦃i j⦄, i ∈ S → j ∈ S → G.Adj i j → col i ≠ col j)
    (K : Finset Ink) (size : 3 ≤ K.card) : Allows G S (fun _ => K) := by
  obtain ⟨f⟩ : Nonempty (Fin 3 ↪ K) :=
    Function.Embedding.nonempty_of_card_le (by simpa using size)
  exact ⟨fun v => (f (col v)).val,fun _ _ => Subtype.property _,
    fun _ _ i j e d => valid i j e (f.injective (Subtype.ext d))⟩

theorem forced_run (ok : Enough G S L) (live : ∀ i ∈ S, 2 ≤ (L i).card)
    (col : V → Fin 3)
    (valid : ∀ ⦃i j⦄, i ∈ S → j ∈ S → G.Adj i j → col i ≠ col j)
    (fail : ¬ Allows G S L) : Run G S L := by
  obtain ⟨T,sub,C,b,x,p,hx,eq,sat,off⟩ := extract ok live fail
  have two : (L x).card = 2 := by
    have low := live x (sub (p.inside hx))
    by_contra no
    apply off
    have inc : insert b C ⊆ S := Finset.insert_subset_iff.mpr
      ⟨sub p.anchor,p.inside.trans sub⟩
    exact constant_palette col (fun _ _ i j => valid (inc i) (inc j)) _ (by omega)
  have every (y) (m : y ∈ C) : (near G T y).card = 2 :=
    (sat _ (p.inside m)).trans (by rw [← eq y m,two])
  have full (y) (m : y ∈ C) : Crowded G S L y := by
    have i := sub (p.inside m)
    have t : (L y).card = 2 := by rw [← eq y m,two]
    exact ⟨i,t,((ok y i).trans t.le).antisymm
      ((every y m).ge.trans (Finset.card_le_card (near_mono sub _)))⟩
  obtain ⟨i,u,j,v,k,w,d,e,f,split⟩ := consecutive p hx every
  refine ⟨i,j,k,full _ u,full _ v,(eq i u).symm.trans (eq j v),d,e,f,sub w,?_⟩
  exact split.imp_left fun a => ⟨full _ a,(eq j v).symm.trans (eq k a)⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.EndPiece
