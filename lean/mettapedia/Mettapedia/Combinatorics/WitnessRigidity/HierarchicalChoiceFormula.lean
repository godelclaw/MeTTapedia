import Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoiceSplits

/-!
# Every entry of the acceptance matrix occurs exactly once
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
open Finset
open scoped Classical
variable {X Y P : Type*} [LinearOrder P]
variable {d : X → X → P} {e : Y → Y → P} {R : X → Y → Prop}
variable {s : Set X} {t : Finset Y} {a : P}


theorem formula [Finite X] (hd : Sym d) (he : Sym e) (hw : Cuts d e)
    (s : Set X) (t : Finset Y) (hs : s.Nonempty) (ht : t.Nonempty) :
    ReadOnce d e s t := by
  let pairs := (t ×ˢ t).filter fun z => z.1 ≠ z.2
  by_cases hp : pairs.Nonempty
  · obtain ⟨⟨y,v⟩,hmem,hmax⟩ := exists_max_image pairs (fun z => e z.1 z.2) hp
    let a := e y v
    obtain ⟨hyv,hne⟩ := mem_filter.mp hmem
    obtain ⟨hy,hv⟩ := mem_product.mp hyv
    have ha : ∃ y ∈ t, ∃ v ∈ t, y ≠ v ∧ e y v = a := ⟨y,hy,v,hv,hne,rfl⟩
    have bound (z) (hz : z ∈ t) (w) (hw : w ∈ t) (hne : z ≠ w) : e z w ≤ a :=
      hmax (z,w) (mem_filter.mpr ⟨mem_product.mpr ⟨hz,hw⟩,hne⟩)
    apply obligations hd (hw.requests y v hne) hs ht bound
    intro x hx
    apply choices he hw ht hx
    intro w hwt
    have hl := proper he hw ha w
    exact formula hd he hw _ _ ⟨x,own hx d a⟩ ⟨w,self hwt d e a⟩
  obtain ⟨y,hy⟩ := ht
  have hh : t = {y} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨hy,?_⟩
    intro v hv
    by_contra hn
    exact hp ⟨(v,y),mem_filter.mpr ⟨mem_product.mpr ⟨hv,hy⟩,hn⟩⟩
  rw [hh]
  exact column hs y
termination_by t.card
decreasing_by exact hl

def feasible (d : X → X → P) (e : Y → Y → P) (b : X × Y → Bool) :=
  ∃ f, Rule d e (fun x y => b (x,y) = true) f

theorem once [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    (hd : Sym d) (he : Sym e) (hw : Cuts d e) :
    Once Set.univ (feasible d e) := by
  let _ := Fintype.ofFinite Y
  have h : Once _ _ := formula hd he hw Set.univ univ Set.univ_nonempty univ_nonempty
  refine h.change (by simp [rect]) ?_
  intro b
  simp [accepts,Wins,feasible,Rule]

end Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
