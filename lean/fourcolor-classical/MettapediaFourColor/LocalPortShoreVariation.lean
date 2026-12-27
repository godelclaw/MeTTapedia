import MettapediaFourColor.LocalPortShoreOffers

/-!
# Strict gain from competing local responses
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

def back (G B : SimpleGraph V) (R : Finset V) :=
  (offers G B Rᶜ).image (fun d => d.symm)

omit [DecidableRel G.Adj] in
theorem back_iff {d : (G \ B).Dart} : d ∈ back G B R ↔ d.symm ∈ offers G B Rᶜ := by
  constructor
  · intro h
    obtain ⟨e,m,rfl⟩ := Finset.mem_image.mp h
    rwa [Dart.symm_symm]
  exact fun h => Finset.mem_image.mpr ⟨_,h,d.symm_symm⟩

omit [DecidableRel G.Adj] in
theorem back_card : (back G B R).card = (offers G B Rᶜ).card := by
  apply Finset.card_image_of_injective
  exact fun _ _ h => by simpa using congrArg (fun d : (G \ B).Dart => d.symm) h

omit [DecidableRel G.Adj] in
theorem common {d : (G \ B).Dart} (l : d ∈ offers G B R) (r : d ∈ back G B R) :
    Join G R := by
  obtain ⟨⟨i,j⟩,L,a,f,u⟩ := offers_iff.mp l
  obtain ⟨_,K,b,k,v⟩ := offers_iff.mp (back_iff.mp r)
  have both : Agree L K R := by
    intro x y m n
    have q := k (Finset.mem_compl.mpr n) (fun e => Finset.mem_compl.mp e m)
    exact (f m n).trans ⟨fun z => (q.mpr z.symm).symm,fun z => (q.mp z.symm).symm⟩
  exact ⟨L,K,d.fst,d.snd,a,b,both,⟨d.adj.1,fun e => d.adj.2 ((f i j).mp e)⟩,u,v⟩

theorem within : offers G B R ∪ back G B R ⊆ exits (G \ B) R := by
  intro d h
  rcases Finset.mem_union.mp h with l|r
  · exact mem_exits.mpr (offers_iff.mp l).1
  obtain ⟨i,j⟩ := (offers_iff.mp (back_iff.mp r)).1
  exact mem_exits.mpr ⟨Finset.notMem_compl.mp j,Finset.mem_compl.mp i⟩

theorem limit (no : ¬ Join G R) (B : SimpleGraph V) :
    (offers G B R).card + (offers G B Rᶜ).card ≤ ports (G \ B) R := by
  have ds : Disjoint (offers G B R) (back G B R) :=
    Finset.disjoint_left.mpr fun _ l r => no (common l r)
  rw [← back_card,← Finset.card_union_of_disjoint ds,price]
  exact Finset.card_le_card within

theorem variation (g : Geometry G) (n : Narrow G p D) (b : Full G B)
    (width : ports (G \ B) R ≤ 4) (l : (offers G B R).Nonempty)
    (r : (offers G B Rᶜ).Nonempty)
    (change : 3 ≤ (offers G B R).card ∨ 3 ≤ (offers G B Rᶜ).card) :
    ∃ q, Better G p q := by
  by_contra no
  have k := limit (G := G) (R := R) (fun u => no (u.gain g n)) B
  have := plural g b l
  have := plural g b r
  omega

end Shore

end
end FourColor.Augment.Local.Port.Height
