import MettapediaFourColor.StraightBareCount
import MettapediaFourColor.StraightPolePentagonCore
import MettapediaFourColor.StraightPolePacking

/-!
# Packing independent pentagons touching large vertices

Greedily take a pentagon of least remaining degree. A step removes at
most three vertices unless every remaining vertex has degree three
among the remaining pentagons. In that case no leaf survives, so all
four removed vertices meet vertices of degree at least eight.
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Dual.Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
namespace BareRim

theorem pack_five (s : Finset W) (h : Pruned G) (five : ∀ p ∈ s, G.degree p = 5) :
    ∃ t ⊆ s, Separate G t ∧ s.card ≤ 4 * t.card ∧
      4 * s.card ≤ 12 * t.card + (s.filter (SeesEight G)).card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · exact ⟨∅,Finset.Subset.refl _,by simp [Separate],by simp,by simp⟩
    obtain ⟨x,hx,least⟩ := Finset.exists_min_image s (fun v => (inFive G s v).card) hs
    let b := insert x (inFive G s x)
    let r := s \ b
    have included : b ⊆ s := Finset.insert_subset hx (Finset.filter_subset _ _)
    have size : b.card = (inFive G s x).card + 1 := Finset.card_insert_of_notMem
      (by simp [inFive])
    have cost : b.card ≤ 4 ∧ 4 * b.card ≤ 12 + (b.filter (SeesEight G)).card := by
      by_cases m : 3 ≤ (inFive G s x).card
      · have all (y) (hy : y ∈ s) : SeesEight G y := by
          have big := m.trans (least y hy)
          rcases (inFive_branch s h five hy big).2 with e|⟨z,hz,sz⟩
          · exact e
          have too := (m.trans (least z hz)).trans
            (Finset.card_le_card (inFive_subset (x := z) s five))
          rw [sz,Finset.card_singleton] at too
          omega
        have eq := (inFive_branch s h five hx m).1
        rw [Finset.filter_true_of_mem (fun y hy => all y (included hy))]
        omega
      omega
    have away (y) (hy : y ∈ r) : x ≠ y ∧ ¬G.Adj x y := by
      obtain ⟨mem,miss⟩ := Finset.mem_sdiff.mp hy
      exact ⟨fun eq => miss (Finset.mem_insert.mpr (.inl eq.symm)),
        fun a => miss (Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr ⟨mem,a⟩)))⟩
    have sub : r ⊆ s := Finset.sdiff_subset
    have miss : x ∉ r := fun hp => (away x hp).1 rfl
    obtain ⟨t,tiny,free,bd,weighted⟩ := ih r ⟨sub,fun l => miss (l hx)⟩
      (fun p hp => five p (sub hp))
    refine ⟨insert x t,Finset.insert_subset hx (tiny.trans sub),?_,?_⟩
    · intro a ha y hy
      rcases Finset.mem_insert.mp ha with rfl|ma <;>
        rcases Finset.mem_insert.mp hy with rfl|my
      · simp
      · exact (away _ (tiny my)).2
      · exact fun edge => (away _ (tiny ma)).2 edge.symm
      exact free _ ma _ my
    have total : r.card + b.card = s.card := Finset.card_sdiff_add_card_eq_card included
    have sub' := Finset.filter_subset_filter (SeesEight G) included
    have split_count := Finset.card_sdiff_add_card_eq_card sub'
    have eq : r.filter (SeesEight G) = s.filter (SeesEight G) \ b.filter (SeesEight G) := by
      ext
      simp only [r,Finset.mem_filter,Finset.mem_sdiff]
      tauto
    rw [← eq] at split_count
    rw [Finset.card_insert_of_notMem (fun m => miss (tiny m))]
    omega

variable [Fintype W]

theorem eight_slots (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) :
    (s.filter (SeesEight G)).card ≤ 8 * tallExtras G := by
  let near (x : W) := if 8 ≤ G.degree x then G.neighborFinset x else ∅
  have sub : s.filter (SeesEight G) ⊆ (LargeFaces G).biUnion near := by
    intro x hx
    obtain ⟨_,v,e,d⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_biUnion.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,?_⟩
    simpa [near,d] using e.symm
  have price (x : W) (_ : x ∈ LargeFaces G) : (near x).card ≤ 8 * (G.degree x - 7) := by
    unfold near
    split
    · rw [card_neighborFinset_eq_degree]; omega
    simp
  have a := (Finset.card_le_card sub).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum price))
  rwa [← Finset.mul_sum] at a

def Pool (G : SimpleGraph W) [G.LocallyFinite] (t : Finset W) :=
  Separate G t ∧ (∀ x ∈ t, G.degree x = 5 ∧ Touch G x) ∧
  5 ≤ t.card ∧ highFives G ≤ 4 * t.card ∧ highFives G ≤ 3 * t.card + 2 * tallExtras G

theorem pool (geo : WheelGeometricDomain.Data R) (h : StripRules R)
    (many : 12 ≤ (LargeFaces G).card) (pr : Pruned G) : ∃ t, Pool G t := by
  let s := (Fives G).filter (Touch G)
  have both (x) (hx : x ∈ s) : G.degree x = 5 ∧ Touch G x := by
    obtain ⟨p,q⟩ := Finset.mem_filter.mp hx
    exact ⟨(Finset.mem_filter.mp p).2,q⟩
  obtain ⟨t,sub,free,b,c⟩ := pack_five s pr (fun x hx => (both x hx).1)
  have d := eight_slots G s
  have e := sixteen geo h many
  change s.card ≤ _ at b
  change 16 ≤ s.card ∧ 15 + tallExtras G ≤ s.card at e
  refine ⟨t,free,fun x hx => both x (sub hx),?_,b,?_⟩
  · omega
  change s.card ≤ _
  omega

end BareRim
end
end FourColor.Augment.Local.Straight.Surround
