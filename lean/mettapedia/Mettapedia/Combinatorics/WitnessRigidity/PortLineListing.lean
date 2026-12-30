import Mettapedia.Combinatorics.WitnessRigidity.PortLineParity

/-!
# Listing each neighbor once and only once
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PortLine
open Finset CrossRead SkipLaw SkipTrace SkipEdge SkipLoad RereadGap TripleCNF
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I A : Type*} {G : I → I → Prop} {m : ℕ} {s : Slots I I m}
variable {i j : I} {x : Bits I} {d y : I → Bits A} {a : A}

structure Listing (s : Slots I I m) (G : I → I → Prop) : Prop where
  lists : ∀ i j, (∃ t, s i t = some j) ↔ G i j
  once : ∀ i j t u, s i t = some j → s i u = some j → t = u

theorem listing [Fintype I] (hd : ∀ i, (nb G i).card ≤ m) : ∃ s : Slots I I m, Listing s G := by
  have he (i) : Nonempty (↥(nb G i) ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe,Fintype.card_fin] using hd i)
  let e (i) := (he i).some
  let f (i) := Function.extend (e i) (fun v => some v.val) (fun _ => none)
  have he' (i) (v : nb G i) : f i (e i v) = some v.val := (e i).injective.extend_apply _ _ _
  have hf (i j t) (h : f i t = some j) : ∃ hj : j ∈ nb G i, e i ⟨j,hj⟩ = t := by
    by_cases hu : ∃ v, e i v = t
    · obtain ⟨v,rfl⟩ := hu
      rw [he'] at h
      cases h
      exact ⟨v.property,rfl⟩
    simp [f,hu] at h
  refine ⟨f,fun i j => ⟨?_,fun h => ⟨_,he' i ⟨j,mem_nb.mpr h⟩⟩⟩,?_⟩
  · rintro ⟨t,ht⟩
    exact mem_nb.mp (hf _ _ _ ht).choose
  · intro i j t u ht hu
    exact (hf _ _ _ ht).choose_spec.symm.trans (hf _ _ _ hu).choose_spec

def scan (s : Slots I I m) (d : I → Bits A) (i : I) (a : A) :=
  parity (word s (fun j => d j a) i) (Fin.last m)

theorem Listing.another (hs : Listing s G) (hh : scan s y i a ≠ scan s d i a) :
    ∃ j, G i j ∧ y j a ≠ d j a := by
  by_contra hn
  apply hh
  refine congrArg (fun z => parity z (Fin.last m)) ?_
  funext t
  unfold word
  cases he : s i t with
  | none => rfl
  | some j => exact by_contra (fun he' => hn ⟨j,(hs.lists i j).mp ⟨t,he⟩,he'⟩)

theorem Listing.single (hs : Listing s G) (hh : ∃! j, G i j ∧ y j a ≠ d j a) :
    scan s y i a ≠ scan s d i a := by
  obtain ⟨j,⟨hg,he⟩,hu⟩ := hh
  obtain ⟨t,ht⟩ := (hs.lists i j).mpr hg
  apply flip_one (t := t)
  · simpa [word,ht,sample] using he
  intro u hn
  cases h : s i u with
  | none => simp [word,h,sample] at hn
  | some k =>
    have hk : k = j := hu k ⟨(hs.lists i k).mp ⟨u,h⟩,by simpa [word,h,sample] using hn⟩
    subst k
    exact hs.once i j u t h ht

end

end Mettapedia.Combinatorics.WitnessRigidity.PortLine
