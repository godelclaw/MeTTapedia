import Mettapedia.Combinatorics.WitnessRigidity.TaggedChainCollapse

/-!
# The complete optimized price spectrum of a union of nested families
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TaggedChain
open Finset Priced TaggedWitness
open scoped Classical

variable {I P : Type*} {k d : ℕ}

theorem covered (i : I) (w : Row I k) (x y : Test I k)
    (e : localHit i w y) (hx : x.1 = i) (le : x.2 ≤ y.2) : localHit i w x := by
  refine ⟨hx,?_⟩
  rcases w with j|z
  · exact le.trans e.2
  exact ⟨(hx.trans e.1.symm).trans e.2.1,le.trans e.2.2⟩

variable [Fintype I]

theorem single (i : I) : freeWidth (localHit (k := k) i) univ ≤ 1 := by
  apply width_le_iff.mpr
  intro s _ h
  apply card_le_one.mpr
  intro w hw v hv
  obtain ⟨x,hx,only⟩ := h w hw
  obtain ⟨y,hy,other⟩ := h v hv
  rcases le_total x.2 y.2 with le | le
  · exact (only v hv (covered i v _ _ hy hx.1 le) le_rfl).symm
  exact other w hw (covered i w _ _ hx hy.1 le) le_rfl

theorem finite [NeZero d] (i : I) :
    best (Fin d) (localHit (k := k) i) univ = min (k+1) d := by
  apply le_antisymm
  · obtain ⟨p,hp⟩ := achieved (Fin d) (localHit (k := k) i) univ
    rw [← hp]
    refine le_min (cap p _) ((width_le_levels p).trans ?_)
    have bound := Nat.mul_le_mul (card_le_univ (univ.image p)) (single (k := k) i)
    simpa only [Fintype.card_fin,mul_one] using bound
  let m := min (k+1) d
  let f : Fin m → Fin (k+1) := Fin.castLE (min_le_left _ _)
  let c : Fin m → Fin d := Fin.castLE (min_le_right _ _)
  have h : Pattern (localHit i) (univ : Finset (Row I k)) (fun j => .inl (f j))
      (fun j => (i,f j)) (fun a b => c a ≤ c b) := by
    refine ⟨fun _ _ eq => Fin.ext (congrArg (fun j : Fin (k+1) => j.val) (Sum.inl.inj eq)),
      fun _ => mem_univ _,fun j => ⟨rfl,le_rfl⟩,?_⟩
    exact fun a b le e => le_antisymm (Fin.le_def.mpr le) (Fin.le_def.mpr e.2)
  simpa only [Fintype.card_fin] using best_iff.mpr (h.realize (c := c))

theorem spectrum (I : Type*) [Fintype I] (k d : ℕ) [NeZero d] :
    best (Fin d) (hit (I := I) (k := k)) univ = Fintype.card I * min (k+1) d := by
  rw [pins.best_eq]
  change ∑ i : I, best (Fin d) (localHit (k := k) i) univ = _
  simp [finite]

end Mettapedia.Combinatorics.WitnessRigidity.TaggedChain
