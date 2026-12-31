import MettapediaFourColor.TwinEarLayout

/-!
# The extra edge gives strict descent without counting hidden vertices
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexEar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region RimWord RingCut
open SimpleGraphDartRotation
variable {W : Type} {H : SimpleGraph W} {A B L R : Set W} {z z' : Fin 6 → W} {x y : W} {ρ : Data H}

namespace Twin

variable (e : Slide H A B z z') (p : Poles H B z' L R)

include e p

theorem Slide.fresh : ¬ ∃ i, z' 3 ∈ branches z z' L R i := by
  rintro ⟨i,m⟩
  rcases roles i with ⟨j,rfl⟩|rfl|rfl|rfl
  · rw [at_rim] at m
    exact e.hold j (.inr (.inl (Eq.symm m)))
  · exact (show (3 : Fin 6) ≠ 0 by decide) (e.second.dist m)
  · exact (e.second.outside 3).2 (p.left m)
  · exact (e.second.outside 3).2 (p.right m)

/-- The additional tip is attached in the reduction only. Its colour
in the restored graph will be chosen by the other side. -/
theorem Slide.pack :
    ∃ K, Packing H (bank B z') z z' L R K := by
  have v (j) : z j ∈ branches z z' L R (rim j) := by rw [at_rim]; rfl
  obtain ⟨K,b,inc,h,m⟩ := (e.frame.blocks p).add (v 3) e.next (e.fresh p)
  refine ⟨K,b,inc,?_,?_,z' 3,fun g => g (.inr (.inl rfl)),?_⟩
  · intro i d
    by_cases f : i = 3
    · exact f.symm ▸ h
    rw [← e.path i d f]
    exact inc _ (v _)
  · intro i x a g
    apply p.rim_only (L := L) (R := R)
    · exact (m g).resolve_right (fun k => a (.inr (.inl k)))
    · exact fun t => a (e.frame.hidden t)
  intro i eq
  have u : z' 3 ∈ K i := eq.symm ▸ (Set.mem_singleton _)
  have f : i = rim 3 := b.separate u h
  subst i
  have l := inc _ (v 3)
  rw [eq] at l
  exact e.next.ne l

omit p in
theorem Slide.expected [Finite W] (model : ∃ L R, Poles H B z' L R)
    (small : Supply H) (conn : H.Connected)
    (disk : PlanarCuts (erase H (· ∉ sideSet B z')) z) :
    Expected (offers (erase H (· ∉ sideSet B z')) z) := by
  obtain ⟨L,R,p⟩ := model
  obtain ⟨K,k⟩ := e.pack p
  exact answers (e.frame.cap_model p k) small conn disk

end Twin

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
