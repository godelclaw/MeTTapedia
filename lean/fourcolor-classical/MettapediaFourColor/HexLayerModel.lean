import MettapediaFourColor.HexLayerCap

/-!
# The two-pole drawing is a strict, visible minor
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexLayer
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open SimpleGraphDartRotation Region RimWord RingCut HexEar
variable {W : Type} {H : SimpleGraph W} {A B : Set W} {z y : Fin 6 → W} {v u : W}
  {ρ : Data H}

variable {L R : Set W} (s : Fence H A B z) (p : Poles H B z L R)
include s p

theorem contacts : ∀ ⦃i j⦄, pairCap.Adj i j → Meets H (pairBlocks z L R i)
    (pairBlocks z L R j) := by
  let C := pairBlocks z L R
  have cycle (i) : Meets H (C (ring i)) (C (ring (i + 1))) := by
    unfold C
    rw [ring_at,ring_at]
    exact ⟨_,rfl,_,rfl,s.rim i⟩
  have l (i : Fin 6) (n : i.val ≤ 3) : Meets H (C 6) (C (ring i)) := by
    unfold C
    rw [ring_at]
    exact Meets.flip (show Meets H {z i} L from ⟨_,rfl,p.arc i n⟩)
  have f (i : Fin 6) (n : i = 0 ∨ 3 ≤ i.val) : Meets H (C 7) (C (ring i)) := by
    unfold C
    rw [ring_at]
    exact Meets.flip (show Meets H {z i} R from ⟨_,rfl,p.way i n⟩)
  have all : ∀ a ∈ links, Meets H (C a.1) (C a.2) := by
    simp only [links,List.forall_mem_cons]
    refine ⟨cycle 0,cycle 1,cycle 2,cycle 3,cycle 4,cycle 5,p.link,
      l 0 (by decide),l 1 (by decide),l 2 (by decide),l 3 (by decide),
      f 3 (by decide),f 4 (by decide),f 5 (by decide),f 0 (by decide),?_⟩
    simp
  rintro i j (e|e)
  · exact all (i,j) e
  exact (all (j,i) e).flip

theorem model [Finite W] (n : 3 ≤ B.ncard) :
    Region.Model H Bᶜ (pairBlocks z L R) pairCap := by
  refine ⟨branch_pair s p,contacts s p,?_,?_⟩
  · obtain ⟨v,a,b,c⟩ := p.spare n
    refine ⟨v,fun h => h a,?_⟩
    intro i g
    rcases classes i with ⟨j,rfl⟩|rfl|rfl
    · rw [ring_at] at g
      exact (s.outside j).2 ((Set.singleton_injective g).symm ▸ a)
    · exact b g
    exact c g
  intro i j v w a b g h m
  obtain ⟨i,rfl,rfl⟩ := exposed p g a
  obtain ⟨j,rfl,rfl⟩ := exposed p h b
  rcases s.chord i j m with rfl|rfl
  · exact next i
  · exact (next j).symm

abbrev Safe (f : Node → Node) := ∀ i, f (ring i) ≠ f (ring (i + 1))
abbrev Direct (f : Node → Node) := ∀ i, (i = f i ∨ line i (f i)) ∧ f (f i) = f i

omit s p in
theorem pieces {f : Node → Node} (d : Direct f) : Pieces pairCap f := by
  intro i t h x y u v
  have leg (a : Node) (ha : f a = i) : t a ↔ t i := by
    obtain ⟨l,r⟩ := d a
    rw [← ha]
    rcases l with e|e
    · rw [← e]
    exact ⟨h ha (r.trans ha) e,h (r.trans ha) ha (Or.symm e)⟩
  exact (leg x u).trans (leg y v).symm |>.mp

end
end FourColor.Augment.Local.Port.Dual.Moment.HexLayer
