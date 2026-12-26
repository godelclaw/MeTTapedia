import MettapediaFourColor.LocalPortSeamCable

/-!
# Four slots leave room for only one pair

Each of the three terminals of a layer reaches a neighbour of
the pivot. These neighbours belong to different components in
the other colouring. If two slots lead to the same component,
there must therefore be at least four. With exactly four, every
such pair consists of the same two slots.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Seam
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}
  {b c : W → F2} {i j : W}

open Bend
variable {x y k w s t : W} {a : Bool}

theorem allowance {A B : Type} [DecidableEq B] {S : Finset A}
    {f : A → B} {u v : A} (count : 3 ≤ (S.image f).card)
    (hu : u ∈ S) (hv : v ∈ S) (ne : u ≠ v) (pair : f u = f v) :
    4 ≤ S.card ∧ (S.card ≤ 4 → ∀ i ∈ S, ∀ j ∈ S, i ≠ j → f i = f j →
      (i = u ∧ j = v) ∨ (i = v ∧ j = u)) := by
  classical
  have erase {p q : A} (m : p ∈ S) (n : q ∈ S) (e : p ≠ q) (eq : f p = f q) :
      4 ≤ S.card ∧ (S.card ≤ 4 → Set.InjOn f (↑(S.erase p) : Set A)) := by
    have le : 3 ≤ ((S.erase p).image f).card := by
      apply count.trans
      apply Finset.card_le_card
      intro t ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      by_cases ip : i = p
      · exact Finset.mem_image.mpr ⟨q,Finset.mem_erase.mpr ⟨e.symm,n⟩,
          eq.symm.trans (congrArg f ip.symm)⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_erase.mpr ⟨ip,hi⟩,rfl⟩
    have size := Finset.card_erase_of_mem m
    have cap : ((S.erase p).image f).card ≤ (S.erase p).card := Finset.card_image_le
    exact ⟨by omega,fun _ => Finset.card_image_iff.mp (by omega)⟩
  refine ⟨(erase hu hv ne pair).1,fun lim i mi j mj ij match' => ?_⟩
  have hit {p} (inj : Set.InjOn f (↑(S.erase p) : Set A)) : i = p ∨ j = p := by
    by_contra! no
    exact ij (inj (Finset.mem_erase.mpr ⟨no.1,mi⟩) (Finset.mem_erase.mpr ⟨no.2,mj⟩) match')
  rcases hit ((erase hu hv ne pair).2 lim) with a|a <;>
    rcases hit ((erase hv hu ne.symm pair.symm).2 lim) with b|b
  · exact (ne (a.symm.trans b)).elim
  · exact .inl ⟨a,b⟩
  · exact .inr ⟨b,a⟩
  exact (ne (a.symm.trans b)).elim

variable {n : ℕ} [NeZero n] {v : Fin n → W}

def place (H : SimpleGraph W) (b : W → F2) (v : Fin n → W) (i : Fin n) :=
  (graph H b).Reachable (v i)

open Classical in
theorem places (h : Pivot H z a b c x) (disk : Divides H z) (wheel : Wheel H x v) :
    3 ≤ ((slots v b c a).image (place H c v)).card := by
  have sep := Bend.apart disk h.after
  rw [Bool.not_not] at sep
  have tag (i) : b (Bend.ends z a i) = b x ∧ c (Bend.ends z a i) = b x := by
    rw [h.bx,Bend.read h.before.2.1,Bend.read h.after.2.1]
    exact ⟨rfl,rfl⟩
  have stay (i) (eq : b i = b x) (ne : i ≠ x) : c i = b x :=
    (h.stay i ne (eq.trans h.bx)).trans h.bx.symm
  obtain ⟨f,_,path⟩ := assign (span h.before) sep tag stay v (fun i e _ => wheel.cover i e)
  let A := (slots v b c a).image (place H c v)
  have mem (i) : place H c v (f i) ∈ A := by
    refine Finset.mem_image.mpr ⟨f i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩,rfl⟩
    · exact (mono ((path i).mono inf_le_left)).symm.trans ((tag i).1.trans h.bx)
    exact (mono ((path i).mono inf_le_right)).symm.trans ((tag i).2.trans h.bx)
  let g (i) : ↥A := ⟨_,mem i⟩
  have inj : Function.Injective g := by
    intro i j eq
    have r : place H c v (f i) = place H c v (f j) := congrArg Subtype.val eq
    have e : (graph H c).Reachable (v (f i)) (v (f j)) := by
      change place H c v (f i) _
      rw [r]
      exact .rfl
    exact sep i j (((path i).mono inf_le_right).trans (e.trans
      ((path j).mono inf_le_right).symm))
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective g inj


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Seam
