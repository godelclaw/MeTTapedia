import Mettapedia.Combinatorics.WitnessRigidity.PercentSavings
import Mettapedia.Combinatorics.WitnessRigidity.PercentMatch

/-!
# Charging each marked occupied edge before the revelation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipEdge
open scoped Classical

noncomputable section

variable {I B : Type*} {G : I → I → Prop} {x y z : Bits I} {i j : I}
variable {H K T : Finset (I × I)} {p q : I × I} {m : Bits I → ℝ}
variable {d : B → Block I} {a c : B} [Fintype I] [Fintype B] {h r e f : ℕ}

def spent (G : I → I → Prop) (H : Finset (I × I)) (d : B → Block I) (a c : B)
    (x : Bits I) := (clash H d a c x) ∩ occupied (released G H (outside d a c) x) x

def onArc (H : Finset (I × I)) (S : Finset I) :=
  (H.filter fun p => p.1 ∈ S).card + (H.filter fun p => p.2 ∈ S).card

def resting (G : I → I → Prop) (d : B → Block I) (a c : B) (x : Bits I) :=
  (shared d a c x).filter (Live G x)

omit [Fintype I] in
theorem reveal_sets (hn : a ≠ c) :
    spent G H d a c x ⊆ occupied (released G H (outside d a c) x) x ∧
    lit G H d a c x ⊆ occupied (released G H (outside d a c) x) x ∧
    Disjoint (lit G H d a c x) (spent G H d a c x) := by
  refine ⟨inter_subset_right,?_,Disjoint.mono (filter_subset _ _) inter_subset_left
    (cuts_disjoint hn)⟩
  intro p hp
  obtain ⟨hl,hr⟩ := mem_filter.mp hp
  exact occupied_iff.mpr ⟨cuts_released hl,by simpa using hr⟩

omit [Fintype I] in
theorem single_cut {U : Finset I} (hc : p ∉ clash H d a c x)
    (hp : p ∈ released G H (outside d a c) x)
    (hd : divided ((d a).reads x \ U) ((d c).reads x \ U) p.1 p.2) :
    p ∈ cuts G H d a c x := by
  obtain ⟨hu,hh⟩ := mem_filter.mp hp
  have he : clash {p} d a c x = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    intro q hq
    obtain ⟨hq,hg⟩ := mem_filter.mp hq
    rw [mem_singleton.mp hq] at hg
    exact hc (mem_filter.mpr ⟨hu,hg⟩)
  have hk : p ∈ released G {p} (outside d a c) x :=
    mem_filter.mpr ⟨mem_singleton_self _,hh⟩
  exact mem_filter.mpr ⟨hu,(mem_filter.mp (divided_cut he hk hd)).2⟩

omit [Fintype I] in
theorem no_active_overlap (ht : spent G H d a c x ⊆ T)
    (hp : p ∈ released G H (outside d a c) x) (hn : p ∉ T)
    (ho : x p.1 = true ∨ x p.2 = true) : p ∉ clash H d a c x :=
  fun hc => hn (ht (mem_inter.mpr ⟨hc,occupied_iff.mpr ⟨hp,ho⟩⟩))

omit [Fintype I] in
theorem active_bound {U : Finset I} (hk : K ⊆ released G H (outside d a c) x \ T)
    (ht : spent G H d a c x ⊆ T) :
    (activeEdges (lhs K) (rhs K) x ((d a).reads x \ U) ((d c).reads x \ U)).card ≤
      (lit G H d a c x \ T).card := by
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro p hp
  obtain ⟨_,hd,ho⟩ := mem_filter.mp hp
  obtain ⟨hu,hn⟩ := mem_sdiff.mp (hk p.property)
  have hc := no_active_overlap ht hu hn (Bool.or_eq_true _ _ |>.mp ho)
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨single_cut hc hu hd,ho⟩,hn⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
