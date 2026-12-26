import MettapediaFourColor.LocalPortSixRectangle
import MettapediaFourColor.LocalPortFaceClass
import MettapediaFourColor.LocalPortMoveGap

/-!
# Realising all four choices from one initial opening

Use the actual exterior class for the punctured dual. If the centre
can be filled we finish. Otherwise the frequency identities apply
in this very class. A chain to each of the four witnesses survives.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Six
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p : W → Ink} {z : Fin 6 → W} {w : Word 6}
  {S : Finset (W → Ink)}

variable [Finite W]

theorem routes (disk : Divides H z) (ok : Vertex.Proper H p)
    (side : ∀ i, H.Adj (z i) (z (i + 1))) :
    (∃ q, Vertex.Route H p q ∧ ¬ Full (q ∘ z)) ∨
    (∃ k, ∀ i j, ∃ q, Vertex.Route H p q ∧ Full (q ∘ z) ∧
      PairAt (q ∘ z) (left k i) (right k j)) := by
  classical
  let := Fintype.ofFinite W
  by_cases win : ∃ q, Vertex.Route H p q ∧ ¬ Full (q ∘ z)
  · exact .inl win
  push Not at win
  let S := Finset.univ.filter (Vertex.Route H p)
  have path {q} (h : q ∈ S) : Vertex.Route H p q := (Finset.mem_filter.mp h).2
  have cl : Closed H S := ⟨fun _ h => Vertex.route_proper ok (path h),
    fun _ h _ s => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(path h).tail s⟩⟩
  have ne : S.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,.refl⟩⟩
  obtain ⟨k,c⟩ := rectangle disk cl ne (fun q h i => cl.good q h (side i))
    (fun q h => win q (path h))
  refine .inr ⟨k,fun i j => ?_⟩
  obtain ⟨q,h,b⟩ := c i j
  exact ⟨q,path h,win q (path h),b⟩

private theorem lone_small :
    ∀ x y z t : Ink, let w : Word 6 := ![0,(0,1),x,y,z,t]
    Proper w → Full w → ∃ i, ∀ j, j ≠ i → w i ≠ w j := by
  decide +kernel

theorem lone (ok : Proper w) (all : Full w) :
    ∃ i, ∀ j, j ≠ i → w i ≠ w j := by
  refine reduce (fun v => ∃ i, ∀ j, j ≠ i → v i ≠ v j) ?_ lone_small ok all
  rintro x y v ⟨i,h⟩
  exact ⟨i,fun j ne e => h j ne (congrArg (fix x y) e)⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Six
