import MettapediaFourColor.LocalPortShoreJoin
import MettapediaFourColor.LocalParityPartition

/-!
# A common gate can be used as the unique crossing of a colour
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Shore
open Fence Dual.Moment.Phase.Region.Splice.Barrier
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G M B H : SimpleGraph V} [DecidableRel G.Adj]
  {p : V → F2} {a : F2} {R S D : Finset V} {x y : V}

open FourColor.Augment.Local.Route

omit [Fintype V] [DecidableEq V] in
theorem Carries.keep (h : Carries H R x)
    (retain : ∀ ⦃i j⦄, i ∈ R → j ∈ R → H.Adj i j → M.Adj i j) :
    Carries M R x := by
  refine ⟨h.1,fun S t => h.2 S ⟨t.1,?_⟩⟩
  exact fun _ _ e l r => t.2 (retain (t.1 l) r e) l r

omit [DecidableRel G.Adj] in
theorem Passage.odd (h : Passage H R) : R.card % 2 = 1 := by
  obtain ⟨_,_,_,l,_⟩ := h
  exact (l.2 R (whole _ _)).mpr l.1

theorem Passage.single_colour (h : Passage (G \ B) R) (g : Geometry G)
    (b : Full G B) : ∃ K, Full (G \ B) K ∧ ports K R = 1 := by
  have one := h.odd
  obtain ⟨x,y,e,l,r⟩ := h
  let T : SimpleGraph V := {
    Adj := fun i j => (G \ B).Adj i j ∧
      ((i ∈ R ↔ j ∈ R) ∨ (i = x ∧ j = y) ∨ (i = y ∧ j = x))
    symm := ⟨fun _ _ v => ⟨v.1.symm,by rcases v.2 with z|z|z <;> tauto⟩⟩
    loopless := ⟨fun _ v => v.1.ne rfl⟩ }
  have sub : T ≤ G \ B := fun _ _ v => v.1
  have ok : Passage T R := by
    refine ⟨x,y,⟨e,.inr (.inl ⟨rfl,rfl⟩)⟩,l.keep ?_,r.keep ?_⟩
    · exact fun _ _ i j v => ⟨v,.inl (iff_of_true i j)⟩
    exact fun _ _ i j v => ⟨v,.inl (iff_of_false (Finset.mem_compl.mp i)
      (Finset.mem_compl.mp j))⟩
  have spare (i) : ∃ j, G.Adj i j ∧ ¬T.Adj i j := by
    obtain ⟨j,u⟩ := b.hit i
    exact ⟨j,b.sub u,fun z => (sub z).2 u⟩
  obtain ⟨K,k⟩ := full_of_spare g (sub.trans sdiff_le) spare ok.even
  have cap : ports K R ≤ 1 := by
    apply Finset.card_le_one.mpr
    have same (d : K.Dart) (m : d ∈ exits K R) : d.fst = x ∧ d.snd = y := by
      obtain ⟨i,j⟩ := mem_exits.mp m
      rcases (k.sub d.adj).2 with z|z|z
      · exact (j (z.mp i)).elim
      · exact z
      exact (j (z.2.symm ▸ l.1)).elim
    intro i hi j hj
    exact Dart.ext _ _ (Prod.ext ((same i hi).1.trans (same j hj).1.symm)
      ((same i hi).2.trans (same j hj).2.symm))
  have a := parity k R
  exact ⟨K,⟨⟨k.sub.trans sub,k.unique⟩,k.hit⟩,by omega⟩

theorem single_iff (g : Geometry G) : Join G R ↔
    ∃ B K, Full G B ∧ Full (G \ B) K ∧ ports K R = 1 := by
  rw [join_iff]
  constructor
  · rintro ⟨B,b,h⟩
    obtain ⟨K,k,z⟩ := h.single_colour g b
    exact ⟨B,K,b,k,z⟩
  rintro ⟨B,K,b,k,z⟩
  obtain ⟨i,j,u,v,e,_⟩ := single K R z
  have other : ports K Rᶜ = 1 := by
    rw [ports,Dual.Moment.Phase.Region.Splice.Barrier.flip]; exact z
  exact ⟨B,b,i,j,k.sub e,carries_of_one k z e u v,
    carries_of_one k other e.symm (Finset.mem_compl.mpr v)
      (fun a => Finset.mem_compl.mp a u)⟩

end Shore

end
end FourColor.Augment.Local.Port.Height
