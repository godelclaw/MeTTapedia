import Mettapedia.Combinatorics.WitnessRigidity.ServiceBand

/-!
# A finite supported service relation has a unique price profile
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {a b u : Finset X} {v : Finset Z} {k l : ℚ}

theorem patch_band (h : Level d s a v b l) (hl : l ≤ k)
    (t : Band d s (a \ b) (v \ localSet d s v b) l) :
    Nonempty (Band d s a v k) := by
  let c := localSet d s v b
  refine ⟨patch b l t.r,patch c l t.w,?_,?_,?_,fun _ hu => patch_cover h t hu,?_⟩
  · intro x hx
    by_cases he : x ∈ b
    · simpa [patch,he] using And.intro h.pos hl
    have hh := t.request _ (mem_sdiff.mpr ⟨hx,he⟩)
    simpa [patch,he] using And.intro hh.1 (hh.2.trans hl)
  · intro z hz
    by_cases he : z ∈ c
    · simpa [patch,he] using And.intro h.pos.le hl
    have hh := t.supply _ (mem_sdiff.mpr ⟨hz,he⟩)
    simpa [patch,he] using And.intro hh.1 (hh.2.trans hl)
  · intro x hx z hz he
    by_cases hb : x ∈ b
    · have hc : z ∈ c := mem_inter.mpr ⟨mem_access.mpr ⟨x,hb,he⟩,hz⟩
      simp [patch,hb,hc]
    have hx' := mem_sdiff.mpr ⟨hx,hb⟩
    by_cases hc : z ∈ c
    · simpa [patch,hb,hc] using (t.request x hx').2
    simpa [patch,hb,hc] using t.order x hx' z (mem_sdiff.mpr ⟨hz,hc⟩) he
  intro f
  have hc : c ⊆ v := inter_subset_right
  have hh := patch_sum v c l t.w (fun x => x*f x)
  rw [patch_sum,inter_eq_right.mpr h.subset,hh,inter_eq_right.mpr hc,
    h.exact_count,t.balance]
  unfold c
  ring

theorem Bound.build (h : Bound d s a v k) (hk : 0 ≤ k) :
    Nonempty (Band d s a v k) := by
  induction a using Finset.strongInductionOn generalizing v k with
  | _ a ih =>
    rcases a.eq_empty_or_nonempty with h₀|ha
    · subst a
      exact ⟨fun _ => 0,fun _ => 0,by simp,fun _ _ => ⟨le_rfl,hk⟩,by simp,
        by simp,by simp⟩
    obtain ⟨b,l,hb,hl⟩ := h.level ha
    obtain ⟨t⟩ := ih _ (sdiff_ssubset hb.subset hb.exists_mem) hb.residual hb.pos.le
    exact patch_band hb hl t

variable [Fintype X]

theorem profile_iff :
    (∃ r w, Profile d s r w) ↔ ∀ x, ∃ z, d x ≤ s z := by
  constructor
  · rintro ⟨r,w,h⟩ x
    by_contra! hh
    have he : access d s {x} = ∅ := by ext; simp [mem_access,hh]
    have ht := h.cover {x}
    norm_num [he] at ht
  intro h
  have hb : Bound d s univ univ (Fintype.card X) := by
    intro u _
    rcases u.eq_empty_or_nonempty with h₀|⟨x,hx⟩
    · simp [h₀,localSet,access]
    obtain ⟨z,hz⟩ := h x
    have ht : (localSet d s univ u).Nonempty :=
      ⟨z,mem_inter.mpr ⟨mem_access.mpr ⟨x,hx,hz⟩,mem_univ _⟩⟩
    exact_mod_cast (card_le_univ u).trans (Nat.le_mul_of_pos_right _ (card_pos.mpr ht))
  obtain ⟨t⟩ := hb.build (Nat.cast_nonneg _)
  refine ⟨t.r,t.w,fun x => (t.request _ (mem_univ x)).1,fun z => (t.supply _ (mem_univ z)).1,
    fun x z => t.order x (mem_univ x) z (mem_univ z),?_,t.balance⟩
  intro u
  simpa only [localSet,inter_univ] using t.cover u (subset_univ _)

theorem canonical (h : ∀ x, ∃ z, d x ≤ s z) :
    ∃! c : (X → ℚ) × (Z → ℚ), Profile d s c.1 c.2 := by
  obtain ⟨r,w,ht⟩ := profile_iff.mpr h
  exact ⟨(r,w),ht,fun _ hh => Prod.ext (hh.unique ht).1 (hh.unique ht).2⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
