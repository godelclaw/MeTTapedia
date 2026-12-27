import MettapediaFourColor.LocalPortShoreRead

/-!
# On paired spheres a failed crossing forces complementary pairs for each live mask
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

def Rigid (G B : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) :=
  offers G B R = ∅ ∨ back G B R = ∅ ∨
    ((offers G B R).card = 2 ∧ (back G B R).card = 2 ∧
     Disjoint (offers G B R) (back G B R) ∧ offers G B R ∪ back G B R = exits (G \ B) R)

theorem rigid (g : Geometry G) (b : Full G B) (four : ports (G \ B) R = 4)
    (no : ¬ Join G R) : Rigid G B R := by
  by_cases l : offers G B R = ∅
  · exact .inl l
  by_cases r : back G B R = ∅
  · exact .inr (.inl r)
  have ds : Disjoint (offers G B R) (back G B R) :=
    Finset.disjoint_left.mpr fun _ h k => no (common h k)
  have t := limit no B
  have u := plural g b (Finset.nonempty_iff_ne_empty.mpr l)
  have v := plural g b (R := Rᶜ) (by
    rw [← Finset.card_pos,← back_card]
    exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr r))
  have card : (exits (G \ B) R).card = 4 := (price (G \ B) R).symm.trans four
  refine .inr (.inr ⟨by omega,by rw [back_card]; omega,ds,
    Finset.eq_of_subset_of_card_le within ?_⟩)
  rw [card,Finset.card_union_of_disjoint ds,back_card]
  omega

theorem Tight.mask (t : Tight G p a R) (g : Geometry G)
    (s : State G M p) (r : rank M = 2) (six : size (req G p) = 6)
    (b : Full G B) (off : ∀ ⦃i j⦄, (req G p).Adj i j → ¬ B.Adj i j) :
    ports (G \ B) R = 4 := by
  have k := (t.five_iff g s r six b).mpr off
  have eq := additive b.sub R
  have := t.nine six
  omega

theorem Tight.lock_iff (t : Tight G p a R) (g : Geometry G)
    (s : State G M p) (r : rank M = 2) (six : size (req G p) = 6) :
    ¬ Misses G p ↔ ∀ B, Full G B →
      (∀ ⦃i j⦄, (req G p).Adj i j → ¬ B.Adj i j) → Rigid G B R := by
  constructor
  · intro no B b off
    exact rigid g b (t.mask g s r six b off)
      fun u => no ((t.omits_iff g s r six).mp u)
  rintro all ⟨B,K,b,k,off⟩
  obtain ⟨i,j,e,l,u⟩ := passage_of_full g b k (t.odd g) (t.mask g s r six b off).le
  let d : (G \ B).Dart := ⟨(i,j),e⟩
  have v : d ∈ offers G B R := offers_iff.mpr ⟨⟨l.1,Finset.mem_compl.mp u.1⟩,
    B,project b _,fun _ _ _ _ => Iff.rfl,l⟩
  have w : d ∈ back G B R := back_iff.mpr (offers_iff.mpr
    ⟨⟨u.1,fun h => Finset.mem_compl.mp h l.1⟩,B,project b _,fun _ _ _ _ => Iff.rfl,u⟩)
  rcases all B b off with z|z|⟨_,_,ds,_⟩
  · rw [z] at v; exact Finset.notMem_empty _ v
  · rw [z] at w; exact Finset.notMem_empty _ w
  exact Finset.disjoint_left.mp ds v w

open SimpleGraphDartRotation GoertzelV24TwoEdgeCutMinimality

theorem supplied {A : Data G} (sphere : BridgelessSphericalCubicMapData A.toRotationSystem)
    (g : Geometry G) (n : Narrow G p D) (paired : Paired A (req G p)) :
    ∃ a R, Tight G p a R ∧ cost G R = 9 ∧
      (∀ x ∈ D, x ∈ R ↔ p x ≠ a) ∧
      (∃ B, Full G B ∧ ports (G \ B) R = 4) ∧
      ((∃ q, Better G p q) ∨ ∀ B, Full G B →
          (∀ ⦃i j⦄, (req G p).Adj i j → ¬ B.Adj i j) → Rigid G B R) := by
  obtain ⟨a,R,t⟩ := find g n.core.good n.small
  have s := best_legal n.core.good
  have k := paired.six sphere n.core.good
  obtain ⟨B,b⟩ := complementary_full g s n.small
  obtain ⟨z,_,f⟩ := t.four g s n.small b k
  refine ⟨a,R,t,z,fun _ v => t.all_sites g n v,⟨_,lift_full b,f⟩,?_⟩
  by_cases h : Misses G p
  · exact .inl (((t.omits_iff g s n.small k).mpr h).gain g n)
  exact .inr ((t.lock_iff g s n.small k).mp h)

end Shore

end
end FourColor.Augment.Local.Port.Height
