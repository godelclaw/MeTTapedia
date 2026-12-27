import MettapediaFourColor.LocalPortEndAlign

/-!
# A necessary obstruction for lists of at least the local degree

The extracted end piece together with its one attachment vertex
fails ordinary colouring with a common palette. In particular, if
the graph already has a three-colouring, an obstruction with lists
of size two or three has an end piece made of two-element lists.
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

theorem extract (ok : Enough G S L) (live : ∀ i ∈ S, 2 ≤ (L i).card)
    (fail : ¬ Allows G S L) :
    ∃ T ⊆ S, ∃ C b x, Last G T C b ∧ x ∈ C ∧
      (∀ y ∈ C, L x = L y) ∧ (∀ y ∈ T, (near G T y).card = (L y).card) ∧
      ¬ Allows G (insert b C) (fun _ => L x) := by
  obtain ⟨T,sub,bad⟩ := critical fail
  have room := smaller ok sub
  have ne : T.Nonempty := by
    by_contra empty
    exact bad.bad ⟨fun _ => 0,fun _ h => (empty ⟨_,h⟩).elim,
      fun _ _ h _ _ => (empty ⟨_,h⟩).elim⟩
  obtain ⟨i,m⟩ := ne
  have size := (live _ (sub m)).trans ((bad.tight m).trans
    (Finset.card_le_card (Finset.filter_subset _ _)))
  obtain ⟨C,b,p⟩ := select size G
  obtain ⟨x,hx⟩ := p.live
  exact ⟨T,sub,C,b,x,p,hx,fun _ h => same room bad p hx h,
    fun _ h => (room _ h).antisymm (bad.tight h),cannot_align room bad p hx⟩

def Crowded (G : SimpleGraph V) (S : Finset V) (L : V → Finset Ink) (x : V) :=
  x ∈ S ∧ (L x).card = 2 ∧ (near G S x).card = 2

/-- An end piece of two-element lists forces three successive tight
vertices or a triangle through two tight vertices. -/
theorem consecutive (p : Last G T C b) (hx : x ∈ C)
    (two : ∀ y ∈ C, (near G T y).card = 2) :
    ∃ i ∈ C, ∃ j ∈ C, ∃ k ∈ T, i ≠ k ∧ G.Adj i j ∧ G.Adj j k ∧
      (k ∈ C ∨ G.Adj i k) := by
  have pair (v) (mv : v ∈ C) :
      ∃ y z, y ∈ C ∧ z ∈ T ∧ G.Adj v y ∧ G.Adj v z ∧ y ≠ z := by
    obtain ⟨y,u,z,w,d⟩ := Finset.one_lt_card.mp (show 1 < (near G T v).card by
      rw [two v mv]; decide)
    obtain ⟨my,a⟩ := mem_near.mp u
    obtain ⟨mz,c⟩ := mem_near.mp w
    rcases p.boundary mv my a with j|rfl
    · exact ⟨y,z,j,mz,a,c,d⟩
    exact ⟨z,y,(p.boundary mv mz c).resolve_right (Ne.symm d),my,c,a,Ne.symm d⟩
  obtain ⟨y,z,my,mz,e,f,d⟩ := pair x hx
  by_cases m : z ∈ C
  · exact ⟨y,my,x,hx,z,mz,d,e.symm,f,Or.inl m⟩
  have eq := (p.boundary hx mz f).resolve_left m
  subst z
  obtain ⟨i,j,mi,mj,a,c,ne⟩ := pair y my
  by_cases u : j ∈ C
  · exact ⟨i,mi,y,my,j,mj,ne,a.symm,c,Or.inl u⟩
  have eq := (p.boundary my mj c).resolve_left u
  subst j
  exact ⟨x,hx,y,my,b,mz,Ne.symm (show b ≠ x from fun r => p.outside (r.symm ▸ hx)),
    e,c,Or.inr f⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.EndPiece
