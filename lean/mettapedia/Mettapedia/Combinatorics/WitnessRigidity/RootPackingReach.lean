import Mettapedia.Combinatorics.WitnessRigidity.RootPackingErasure

/-!
# Directed cuts and reachability after erasures
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RootPacking
open Finset
open scoped Classical

variable {X I : Type*}

noncomputable section

variable {root : I → X} {R : X → X → Prop} {x : X} {D S : Finset X}

def Reaches (root : I → X) (R : X → X → Prop) (D : Finset X) (x : X) :=
  ∃ i S, Built R (root i) S ∧ Disjoint D S ∧ x ∈ S

theorem Reaches.next (h : Reaches root R D x) {y : X} (hr : R x y) (hy : y ∉ D) :
    Reaches root R D y := by
  obtain ⟨i,S,p,hd,hx⟩ := h
  exact ⟨i,insert y S,p.add hx hr,disjoint_insert_right.mpr ⟨hy,hd⟩,mem_insert_self _ _⟩

variable [Fintype I] [Fintype X]

theorem Fan.reaches (h : Fan root R) (hd : D.card < Fintype.card I) (hx : x ∉ D) :
    Reaches root R D x := by
  by_contra hn
  let U := univ.filter (fun y => y ∉ D ∧ ¬ Reaches root R D y)
  have he : U.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,hx,hn⟩⟩
  have hr : ∀ i, root i ∉ U := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hi).2
    exact h₂ ⟨i,_,.start,disjoint_singleton_right.mpr h₁,mem_singleton_self _⟩
  refine hd.not_ge ((h he hr).trans (card_le_card ?_))
  intro y hy
  obtain ⟨ho,z,hz,h₀⟩ := (mem_filter.mp hy).2
  obtain ⟨ha,hb⟩ := (mem_filter.mp hz).2
  by_contra hk
  exact ho (mem_filter.mpr ⟨mem_univ _,hk,fun hu => hb (hu.next h₀ ha)⟩)

omit [Fintype I] in
theorem Built.avoid (h : Built R x S) {U : Finset X} (hx : x ∉ U)
    (hd : Disjoint (boundary R U) S) : Disjoint U S := by
  induction h with
  | start => exact disjoint_singleton_right.mpr hx
  | @add V a b _ ha hr ih =>
    obtain ⟨_,hv⟩ := disjoint_insert_right.mp hd
    have hh := ih hv
    refine disjoint_insert_right.mpr ⟨fun hb => ?_,hh⟩
    exact disjoint_left.mp hv (mem_filter.mpr
      ⟨mem_univ _,fun hu => disjoint_left.mp hh hu ha,b,hb,hr⟩) ha

theorem fan_iff : Fan root R ↔
    ∀ D : Finset X, D.card < Fintype.card I → ∀ x ∉ D, Reaches root R D x := by
  refine ⟨fun h _ hd _ hx => h.reaches hd hx,fun hr U hu hn => ?_⟩
  by_contra! h
  obtain ⟨x,hx⟩ := hu
  have ho : x ∉ boundary R U := fun he => (mem_filter.mp he).2.1 hx
  obtain ⟨i,S,p,hd,hs⟩ := hr _ h x ho
  exact disjoint_left.mp (p.avoid (hn i) hd) hx hs

end

end Mettapedia.Combinatorics.WitnessRigidity.RootPacking
