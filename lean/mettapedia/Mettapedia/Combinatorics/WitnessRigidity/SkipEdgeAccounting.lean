import Mettapedia.Combinatorics.WitnessRigidity.SkipEdgeClasses

/-!
# Every charged active edge comes from a privately split pair
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipEdge
open Finset CrossMass CrossRead SkipLaw SkipTrace
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {x y z : Bits I} {i j : I} {U F : Finset I}
variable {b : Block I} {d : B → Block I} {a c : B} {w m : Bits I → ℝ} {P : Bits I → Prop}
variable {H K : Finset (I × I)} {p q : I × I} {O : Bits I → Finset I}
variable [Fintype B] {h r e : ℕ}

theorem clash_left (hn : clash H d a c x = ∅)
    (hp : p ∈ released G H (outside d a c) x) (hi : Incident p i)
    (ha : i ∈ (d a).reads x) : Private d a x i := by
  refine ⟨ha,fun k hk => ?_⟩
  by_contra hg
  have hh : k ≠ c := by rintro rfl; exact clash_free hn hp hi ha hk
  have ho := mem_out hk hg hh
  obtain ⟨_,hl,hr,_⟩ := mem_filter.mp hp
  rcases hi with rfl|rfl
  · contradiction
  · contradiction

theorem clash_right (hn : clash H d a c x = ∅)
    (hp : p ∈ released G H (outside d a c) x) (hi : Incident p i)
    (hc : i ∈ (d c).reads x) : Private d c x i := by
  refine ⟨hc,fun k hk => ?_⟩
  by_contra hg
  have hh : k ≠ a := by rintro rfl; exact clash_free hn hp hi hk hc
  have ho := mem_out hk hh hg
  obtain ⟨_,hl,hr,_⟩ := mem_filter.mp hp
  rcases hi with rfl|rfl
  · contradiction
  · contradiction

theorem divided_cut (hn : clash H d a c x = ∅)
    (hp : p ∈ released G H (outside d a c) x)
    (hd : divided ((d a).reads x \ U) ((d c).reads x \ U) p.1 p.2) :
    p ∈ cuts G H d a c x := by
  obtain ⟨hu,_,_,hg⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hu,?_,hg⟩
  rcases hd with ⟨hl,hr⟩|⟨hl,hr⟩
  · exact Or.inl ⟨clash_left hn hp (Or.inl rfl) (mem_sdiff.mp hl).1,
      clash_right hn hp (Or.inr rfl) (mem_sdiff.mp hr).1⟩
  · exact Or.inr ⟨clash_right hn hp (Or.inl rfl) (mem_sdiff.mp hl).1,
      clash_left hn hp (Or.inr rfl) (mem_sdiff.mp hr).1⟩

theorem active_control (hn : clash H d a c x = ∅) (U : Finset I)
    (hk : K = released G H (outside d a c) x) :
    (activeEdges (lhs K) (rhs K) x ((d a).reads x \ U) ((d c).reads x \ U)).card ≤
      (lit G H d a c x).card := by
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro p hp
  obtain ⟨_,hd,ho⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨divided_cut hn (show p.val ∈ released G H (outside d a c) x by
    rw [← hk]; exact p.property) hd,ho⟩

variable [Fintype I]

theorem overlap_control (hn : clash H d a c x = ∅)
    (hk : K = released G H (outside d a c) x)
    (ha : i ∈ (d a).reads x) (hc : i ∈ (d c).reads x) : i ∈ excluded K := by
  by_contra hi
  obtain ⟨p,hp,hg⟩ := excluded_iff.mp hi
  rw [hk] at hp
  exact clash_free hn hp hg ha hc

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipEdge
