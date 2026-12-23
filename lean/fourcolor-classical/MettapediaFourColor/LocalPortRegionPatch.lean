import MettapediaFourColor.LocalPortRegionContract

/-!
# Disk regions supplied by partial stars

Take the hub, any subset of its petals and any independent second
layer supported by those petals. Both shores are connected. This
includes singletons and does not impose any distance between
different regions.
-/
namespace FourColor.Augment.Local.Port.Region
open Equiv Equiv.Perm SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap QuotientDartGeometry SingleClusterQuotient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Wheel

variable {V : Type} {G : SimpleGraph V} {x : V} {K : Set V}

structure Patch (G : SimpleGraph V) (x : V) (K : Set V) : Prop where
  center : x ∈ K
  support : ∀ v ∈ K, v ∉ core G x → ∃ y ∈ K, G.Adj x y ∧ G.Adj y v
  spaced : ∀ v ∈ K, v ∉ core G x → ∀ w ∈ K, w ∉ core G x → ¬ G.Adj v w

theorem singleton (x : V) : Patch G x {x} :=
  ⟨rfl,fun _ e off => False.elim (off (.inl e)),fun _ e off => False.elim (off (.inl e))⟩

theorem Patch.connected (h : Patch G x K) : (G.induce K).Connected := by
  let c : K := ⟨x,h.center⟩
  have radial {v} (m : v ∈ K) (e : G.Adj x v) :
      (G.induce K).Reachable c ⟨v,m⟩ := Adj.reachable e
  have reach (v : K) : (G.induce K).Reachable c v := by
    obtain ⟨v,m⟩ := v
    by_cases on : v ∈ core G x
    · rcases on with rfl|e
      · exact .refl _
      exact radial m e
    obtain ⟨y,k,e,f⟩ := h.support v m on
    exact (radial k e).trans (Adj.reachable f)
  let _ : Nonempty K := ⟨c⟩
  exact ⟨fun v w => (reach v).symm.trans (reach w)⟩

variable [Finite V] [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (con : G.Connected)

include geo con in
theorem Patch.complement (h : Patch G x K) : (G.induce Kᶜ).Connected := by
  obtain ⟨w,e⟩ := (G.degree_pos_iff_exists_adj x).mp
    (lt_of_lt_of_le (by decide : 0 < 5) (geo.minimum_degree x))
  have start : (G.induce (∅ : Set V)ᶜ).Connected := by
    rw [Set.compl_empty]
    exact (SimpleGraph.induceUnivIso G).connected_iff.mpr con
  have first := detour_connected start (detour geo e (.inl rfl) (by simp))
  let inner := K ∩ core G x
  have part : inner = insert x (∅ : Set V) ∪ (K ∩ G.neighborSet x) := by
    ext z
    simp [inner,core]
    by_cases eq : z = x
    · simp [eq,h.center]
    simp [eq]
  have middle : (G.induce innerᶜ).Connected := by
    rw [part]
    apply Wheel.peel geo first
    intro v hv
    refine ⟨x,.inl rfl,(show G.Adj x v from hv.2).symm,?_⟩
    rintro u ((hu|hu)|hu) _
    · exact .inl hu
    · exact False.elim hu
    exact .inr hu.2
  let outer := K \ core G x
  have whole : inner ∪ outer = K := by
    ext v
    simp only [inner,outer, Set.mem_union,Set.mem_inter_iff,Set.mem_sdiff]
    tauto
  rw [← whole]
  apply Wheel.peel geo middle
  intro v hv
  obtain ⟨y,my,xy,yv⟩ := h.support v hv.1 hv.2
  refine ⟨y,⟨my,.inr xy⟩,yv.symm,?_⟩
  rintro u (hu | hu) vu
  · rcases hu.2 with rfl | xu
    · exact (hv.2 (.inr vu.symm)).elim
    by_cases eq : u = y
    · exact .inl eq
    exact .inr ((geo.four_cycle_chord x y v u xy yv vu xu.symm
      (fun z => hv.2 (.inl z.symm)) (Ne.symm eq)).resolve_left (fun f => hv.2 (.inr f)))
  exact (h.spaced v hv.1 hv.2 u hu.1 hu.2 vu).elim

end
end FourColor.Augment.Local.Port.Region
