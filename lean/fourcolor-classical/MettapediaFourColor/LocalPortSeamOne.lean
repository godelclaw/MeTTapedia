import MettapediaFourColor.LocalPortSeamForms

/-!
# Five turns or one tied position

When all five positions turn, it suffices to find a petal word
avoiding the seams. With one tie, arrange for the two neighbouring
petals to agree, then choose the last colour using the actual hat.
-/
namespace FourColor.Augment.Local.Port.Dual.RingWalk
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Crown
variable {u v : Word 5}
private theorem five (b : Locked u v) (x : Word 5)
    (plan : ∀ i, Bend u i ∧ x i ≠ x (i + 1) ∧ x i ≠ u i ∧ x i ≠ u (i + 1)) : False := by
  obtain ⟨r,l,g⟩ := b.avoids x
  exact l.denies (x := x) fun i =>
    ⟨(plan i).2.1,(plan i).2.2.1,(g _ (plan i).1).symm,(plan i).2.2.2⟩

private theorem four (b : Locked u v) (x : Word 5)
    (plan : u 0 = u 1 ∧ x 1 = x 4 ∧
      ∀ i, i ≠ 0 → Bend u i ∧ x i ≠ u i ∧ x i ≠ u (i + 1) ∧ (i ≠ 4 → x i ≠ x (i + 1))) :
    False := by
  obtain ⟨r,l,g⟩ := b.avoids x
  obtain ⟨a,d,e,f⟩ := (show ∀ y z t : Ink, ∃ a : Ink, a ≠ y ∧ a ≠ z ∧ a ≠ t
    by decide +kernel) (x 1) (u 0) (r 0)
  let y (i : Fin 5) := if i = 0 then a else x i
  apply l.denies (x := y)
  intro i
  by_cases h : i = 0
  · subst i
    have ax : y 0 = a := rfl
    have xy : y (0+1) = x 1 := rfl
    rw [ax,xy,zero_add]
    exact ⟨d,e,f,e.trans_eq plan.1⟩
  have ⟨c,m,n,p⟩ := plan.2.2 _ h
  have eq : y i = x i := by simp [y,h]
  rw [eq]
  refine ⟨?_,m,(g i c).symm,n⟩
  by_cases t : i = 4
  · subst i
    exact (d.trans_eq plan.2.1).symm
  have nz : i + 1 ≠ 0 :=
    (show ∀ k : Fin 5, k ≠ 4 → k+1 ≠ 0 by decide +kernel) _ t
  simpa only [y,nz,ite_false] using p t

theorem single_tie (b : Locked u v)
    (h : u = band 00102 ∨ u = band 00121 ∨ u = band 00123 ∨
      u = band 01012 ∨ u = band 01023) : False := by
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact four b (band 13213) (by decide +kernel)
  · exact four b (band 12032) (by decide +kernel)
  · exact four b (band 12012) (by decide +kernel)
  · exact five b (band 23201) (by decide +kernel)
  exact five b (band 23101) (by decide +kernel)

end
end FourColor.Augment.Local.Port.Dual.RingWalk
