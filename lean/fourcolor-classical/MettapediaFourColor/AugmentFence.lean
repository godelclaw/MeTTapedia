import MettapediaFourColor.AugmentPaired

/-!
# An even shore that forces a change of phase

Suppose an odd number of matching edges leave an even shore. At every
inner boundary vertex a same-sign matched pair is locked by a connected
piece of the old remainder. Any completion has to change phase inside
that piece. The pieces for different shores may be disjoint even when
the shores are nested.
-/
namespace FourColor.Augment
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type} {G M N : SimpleGraph V} {q r : V → F2}

private theorem closed_even (s : State G N r) (S : Finset V)
    (closed : ∀ x ∈ S, ∃ y ∈ S, N.Adj x y) : Even S.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨x,hx⟩ := h
      obtain ⟨y,hy,e⟩ := closed x hx
      have hy' := Finset.mem_erase.mpr ⟨e.ne.symm,hy⟩
      have even := ih ((S.erase x).erase y)
        (Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset _ _) (Finset.erase_ssubset hx))
        (by
          intro z hz
          obtain ⟨zy,a⟩ := Finset.mem_erase.mp hz
          obtain ⟨zx,k⟩ := Finset.mem_erase.mp a
          obtain ⟨w,hw,u⟩ := closed z k
          have wx : w ≠ x := by rintro rfl; exact zy (s.unique u.symm e)
          have wy : w ≠ y := by rintro rfl; exact zx (s.unique u.symm e.symm)
          exact ⟨w,Finset.mem_erase.mpr ⟨wy,Finset.mem_erase.mpr ⟨wx,hw⟩⟩,u⟩)
      rw [← Finset.card_erase_add_one hx,← Finset.card_erase_add_one hy',add_assoc]
      exact even.add (by decide)
    simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- The mask need only be compared on the specified patch. -/
structure Fence (G M : SimpleGraph V) (q : V → F2) where
  shore : Finset V
  out : Finset V
  patch : Set V
  even : Even shore.card
  odd : Odd out.card
  inner : out ⊆ shore
  exposed : ∀ x ∈ out, ∃ z, z ∉ shore ∧ G.Adj x z
  pins : ∀ x ∈ shore, ∀ z, z ∉ shore → G.Adj x z →
    ∃ y, M.Adj x y ∧ x ∈ patch ∧ y ∈ patch ∧ q x = q y ∧ (y ∉ shore ↔ x ∈ out)

namespace Fence
variable (f : Fence G M q)

/-- This argument allows arbitrary simultaneous changes, including
alternating cycles and any number of newly occupied edges. -/
theorem disturbed (s : State G M q) (t : State G N r) (full : ∀ x, ¬Free N x) :
    ∃ x ∈ f.patch, ∃ y ∈ f.patch, r x - q x ≠ r y - q y := by
  classical
  by_contra! quiet
  have locked (x) (hx : x ∈ f.shore) (z) (hz : z ∉ f.shore) (e : G.Adj x z) :
      ∃ y, N.Adj x y ∧ (y ∉ f.shore ↔ x ∈ f.out) := by
    obtain ⟨y,m,a,b,c,k⟩ := f.pins x hx z hz e
    have eq := quiet x a y b
    rw [c] at eq
    refine ⟨y,?_,k⟩
    by_contra no
    exact t.signs (s.sub m) no (sub_left_inj.mp eq)
  have h : Even (f.shore \ f.out).card := by
    apply closed_even t
    intro x h
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp h
    obtain ⟨y,m⟩ := not_forall_not.mp (full x)
    have i : y ∈ f.shore := by
      by_contra n
      obtain ⟨w,k,p⟩ := locked x a y n (t.sub m)
      exact b (p.mp ((t.unique m k) ▸ n))
    have o : y ∉ f.out := by
      intro d
      obtain ⟨z,l,e⟩ := f.exposed y d
      obtain ⟨w,k,p⟩ := locked y i z l e
      exact p.mpr d ((t.unique m.symm k) ▸ a)
    exact ⟨y,Finset.mem_sdiff.mpr ⟨i,o⟩,m⟩
  have count := Finset.card_sdiff_add_card_eq_card f.inner
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := f.even
  obtain ⟨w,hw⟩ := f.odd
  omega

/-- Count a separate changed vertex in every disjoint patch. This also
bounds the distance from the old signs up to global reversal. -/
theorem many [Fintype V] {I : Type} [Fintype I] (family : I → Fence G M q)
    (sep : Pairwise fun i j => Disjoint (family i).patch (family j).patch)
    (s : State G M q) (t : State G N r) (full : ∀ x, ¬Free N x) (phase : F2) :
    Fintype.card I ≤ (Finset.univ.filter fun x => r x - q x ≠ phase).card := by
  classical
  have existsAt (i) : ∃ x ∈ (family i).patch, r x - q x ≠ phase := by
    obtain ⟨x,h,y,k,e⟩ := (family i).disturbed s t full
    by_cases b : r x - q x = phase
    · exact ⟨y,k,fun d => e (b.trans d.symm)⟩
    exact ⟨x,h,b⟩
  choose v atV change using existsAt
  rw [← Finset.card_univ]
  apply Finset.card_le_card_of_injOn v
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,change i⟩
  intro i _ j _ eq
  by_contra ne
  exact Set.disjoint_left.mp (sep ne) (atV i) (eq.symm ▸ atV j)

end Fence
end
end FourColor.Augment
