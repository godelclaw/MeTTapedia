import MettapediaFourColor.HexLayerSeven

/-!
# Counting neighbours on three consecutive sites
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

def width (H : SimpleGraph W) (A : Set W) (x : W) := (near H A x).ncard

variable [Finite W]

theorem wide_two {i} (m : Wide H A z i) : 2 ≤ width H A (z i) := by
  obtain ⟨x,h,u,g,d⟩ := m
  rw [← Set.ncard_pair d]
  exact Set.ncard_le_ncard (by
    rintro v (rfl|rfl)
    · exact h
    · exact g)

theorem thin_two (d : width H A v ≤ 2) : Thin H A v := by
  intro a b c x y f n
  by_contra g
  push Not at g
  have t : ({a,b,c} : Set W).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨a,b,c,n,g.1.symm,g.2.symm,rfl⟩
  have sub : ({a,b,c} : Set W) ⊆ near H A v := by
    rintro i (rfl|rfl|rfl)
    · exact x
    · exact y
    · exact f
  have lo := (Set.ncard_le_ncard sub).trans d
  omega

theorem weight (w : ∀ i, Wide H A z i) (d : ¬ Three H A z) :
    7 ≤ width H A (z 0) + width H A (z 1) + width H A (z 2) := by
  have h := wide_two (w 0)
  have g := wide_two (w 1)
  have k := wide_two (w 2)
  by_contra n
  apply d
  intro i l
  apply thin_two
  rcases (show ∀ i : Fin 6, i.val < 3 → i = 0 ∨ i = 1 ∨ i = 2 by
    decide +kernel) i l with rfl|rfl|rfl <;> omega

theorem degree [H.LocallyFinite] (s : Fence H A B z) (i : Fin 6) :
    H.degree (z i) = width H A (z i) + width H B (z i) + 2 := by
  classical
  let L := near H A (z i)
  let R := near H B (z i)
  let T : Set W := {z (i - 1),z (i + 1)}
  have size : T.ncard = 2 := Set.ncard_pair
    (s.dist.ne ((show ∀ i : Fin 6, i - 1 ≠ i + 1 by decide +kernel) i))
  have p : Disjoint L R := Set.disjoint_left.mpr
    (fun _ a b => Set.disjoint_left.mp s.apart a.1 b.1)
  have q : Disjoint (L ∪ R) T := by
    rw [Set.disjoint_left]
    have far (j) : z j ∉ L ∪ R :=
      fun h => h.elim (fun a => (s.outside _).1 a.1) (fun b => (s.outside _).2 b.1)
    rintro x h (rfl|rfl) <;> exact far _ h
  have eq : (H.neighborFinset (z i) : Set W) = L ∪ R ∪ T := by
    ext x
    rw [Finset.mem_coe,mem_neighborFinset]
    constructor
    · intro a
      by_cases m : x ∈ A
      · exact .inl (.inl ⟨m,a⟩)
      by_cases n : x ∈ B
      · exact .inl (.inr ⟨n,a⟩)
      obtain ⟨j,rfl⟩ := s.all _ m n
      right
      rcases s.chord i j a with h|h
      · exact .inr (congrArg z h)
      exact .inl (congrArg z (eq_sub_of_add_eq h.symm))
    rintro ((u|u)|rfl|rfl)
    · exact u.2
    · exact u.2
    · simpa using (s.rim (i - 1)).symm
    exact s.rim i
  rw [← card_neighborFinset_eq_degree,← Set.ncard_coe_finset,eq,Set.ncard_union_eq q,
    Set.ncard_union_eq p,size]
  rfl

end
end FourColor.Augment.Local.Port.Dual.Moment.HexLayer
