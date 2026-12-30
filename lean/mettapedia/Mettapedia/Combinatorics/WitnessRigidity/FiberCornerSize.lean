import Mettapedia.Combinatorics.WitnessRigidity.FiberCornerSplice

/-!
# The minimum uniform reserve bound over all skipped sets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberCorner
open Finset CrossRead SkipLaw SkipTrace PercentRead FiberMonitor FiberReserve
open scoped Classical

noncomputable section


variable {I B V : Type} [Fintype I] [AddCancelCommMonoid V]
variable {v : I → V} {s : V} {x y z p q : Bits I} {S T U : Finset I} {i j : I}
variable {d : B → Block I} {a c : B} {G : I → I → Prop}

variable {h : ℕ}

def Short (v : I → V) (h : ℕ) :=
  ∀ T, ∃ S : Finset I, S ⊆ T ∧ S.card ≤ h ∧ forms v S = forms v T

def Irredundant (v : I → V) (T : Finset I) :=
  ∀ i ∈ T, forms v (T.erase i) ≠ forms v T

theorem irredundant (v : I → V) (T : Finset I) :
    ∃ S, S ⊆ T ∧ Irredundant v S ∧ forms v S = forms v T := by
  let L := T.powerset.filter fun S => forms v S = forms v T
  have ht : T ∈ L := by simp [L]
  obtain ⟨S,hs,hh⟩ := exists_min_image L card ⟨_,ht⟩
  obtain ⟨hs,he⟩ := mem_filter.mp hs
  refine ⟨S,mem_powerset.mp hs,?_,he⟩
  intro i hi h
  have hu : S.erase i ∈ L := mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hs)),h.trans he⟩
  exact (card_erase_lt_of_mem hi).not_ge (hh _ hu)

theorem short_iff : Short v h ↔ ∀ S, Irredundant v S → S.card ≤ h := by
  constructor
  · intro hh S hs
    obtain ⟨T,ht,hc,he⟩ := hh S
    refine le_trans (card_le_card ?_) hc
    intro i hi
    by_contra hn
    apply hs _ hi
    apply Subset.antisymm (mono _ (erase_subset _ _))
    rw [← he]
    exact mono _ (subset_erase.mpr ⟨ht,hn⟩)
  intro hh T
  obtain ⟨S,hs,hi,he⟩ := irredundant v T
  exact ⟨_,hs,hh S hi,he⟩

theorem short_of_light (hv : Light v h) : Short v h := by
  intro T
  have hh (r : Finset I → ℕ) (hr : Ranked (forms v) r) (hu : ∀ S, r S ≤ h) :
      ∃ S : Finset I, S ⊆ T ∧ S.card ≤ h ∧ forms v S = forms v T := by
    obtain ⟨S,hs,_,he,hc⟩ := hr.enlarge (Subset.refl ∅) rfl (by simp) (empty_subset T)
    exact ⟨_,hs,hc.trans (hu S),he⟩
  rcases hv with he|⟨he,hb⟩
  · refine hh _ (ranked v) fun S => ?_
    have := (card_le_card (full v S)).trans he
    omega
  refine hh _ (parity_rank he) fun S => ?_
  have hu := Nat.log_mono_right (b := 2) ((card_le_card (full v S)).trans hb)
  rwa [Nat.log_pow (by decide)] at hu

theorem reserve (hv : Short v h) (d : B → Block I) (hx : cell v s x) :
    ∃ S : Finset I, S.card ≤ h ∧ Selected d v s S x := by
  obtain ⟨S,hs,hc,he⟩ := hv (univ.filter (Skip d x))
  refine ⟨S,hc,hx,fun _ hi => (mem_filter.mp (hs hi)).2,?_⟩
  intro i hi hn
  by_contra hh
  exact hn (discarded hs he (mem_filter.mpr ⟨mem_univ _,fun k hk => hh ⟨k,hk⟩⟩) hi)

end

end Mettapedia.Combinatorics.WitnessRigidity.FiberCorner
