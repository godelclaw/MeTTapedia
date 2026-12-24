import MettapediaFourColor.LocalPortDestinations

/-!
# Counting incoming requests at a high vertex

An incoming route has a unique opposite spoke even when the
flanks at the receiving end no longer have zero fees. Thus the
requests use different sixes and their sources are independent.
A direct high contact uses a different place again.
-/
namespace FourColor.Augment.Local.Port.Wheel.Budget
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open CurvatureSixStarSupply
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
    {x y z u v : V}

omit [Fintype V] in
theorem Across.reverse (a : Across G y x z) (hi : 7 ≤ G.degree y) :
    Across G z x y :=
  ⟨a.second.symm,a.first.symm,hi,a.different.symm,fun e => a.far e.symm,
    fun _ e f => a.sole _ f.symm e.symm⟩

def sources (G : SimpleGraph V) [G.LocallyFinite] (z : V) : Finset V :=
  (high G).filter fun y => z ∈ destinations G y

theorem incoming (h : y ∈ sources G z) :
    ∃ x, G.degree x = 6 ∧ Across G z x y := by
  obtain ⟨hi,hz⟩ := Finset.mem_filter.mp h
  obtain ⟨x,c,a⟩ := reach.mp hz
  exact ⟨x,c.six,a.reverse (Finset.mem_filter.mp hi).2⟩

variable (geo : WheelGeometricDomain.Data R)
include geo

theorem source_independent (hy : y ∈ sources G z) (hv : v ∈ sources G z) : ¬G.Adj y v := by
  obtain ⟨x,h,a⟩ := incoming hy
  obtain ⟨u,_,b⟩ := incoming hv
  by_cases e : x = u
  · subst u
    exact fun link => link.ne (a.unique geo b h)
  exact a.independent geo b e

theorem incoming_bound (z : V) :
    (sources G z).card + contacts G z ≤ other G z := by
  let s := (G.neighborFinset z).filter (fun x => G.degree x ≠ 5)
  let t := fun x => 7 ≤ G.degree x
  have high_eq : contacts G z = (s.filter t).card := by
    unfold contacts
    congr 1
    ext x
    simp [high,s,t,adj_comm]
    grind
  have via : ∀ y ∈ sources G z, ∃ x, G.degree x = 6 ∧ Across G z x y :=
    fun _ h => incoming h
  let _ : Nonempty V := ⟨z⟩
  choose! pick good path using via
  have count : (sources G z).card ≤ (s.filter fun x => ¬t x).card := by
    apply Finset.card_le_card_of_injOn pick
    · intro y hy
      change pick y ∈ Finset.filter _ s
      simp only [s,Finset.mem_filter,mem_neighborFinset,t]
      exact ⟨⟨(path y hy).first,by rw [good y hy]; decide⟩,by rw [good y hy]; decide⟩
    intro y hy v hv e
    exact (path y hy).unique geo (e.symm ▸ path v hv) (good y hy)
  rw [row,high_eq,add_comm]
  exact (Nat.add_le_add_left count _).trans_eq (Finset.card_filter_add_card_filter_not (s := s) t)

end
end FourColor.Augment.Local.Port.Wheel.Budget
