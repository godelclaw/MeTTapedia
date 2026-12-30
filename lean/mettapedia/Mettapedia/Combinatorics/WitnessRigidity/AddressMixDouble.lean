import Mettapedia.Combinatorics.WitnessRigidity.ReplicationAlias
import Mettapedia.Combinatorics.WitnessRigidity.AddressMixOnce

/-!
# The exact logical history of a scan over doubled sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead ResidualMemory SkipProgram ProbeProjection Replication
open scoped Classical

noncomputable section

variable {I B A : Type} {L : List I} {w : Bits (I ⊕ B)}

def double (e : B ↪ I) : Wiring I (I ⊕ B) where
  tap := Sum.elim some (fun b => some (e b))
  mask := fun _ => false

theorem bit_original (e : B ↪ I) (x : Bits I) (i : I) :
    (double e).bit x (.inl i) = x i := by simp [Wiring.bit,double]

theorem bit_copy (e : B ↪ I) (x : Bits I) (b : B) :
    (double e).bit x (.inr b) = x (e b) := by simp [Wiring.bit,double]

theorem copied [Fintype I] [Fintype B] (e : B ↪ I) :
    aliases (double e) univ = univ.image e := by
  ext i
  rw [mem_aliases,mem_image]
  constructor
  · rintro ⟨j,_,k,_,hn,hj,hk⟩
    cases j with
    | inr b => exact ⟨b,mem_univ _,Option.some.inj hj⟩
    | inl a =>
      cases k with
      | inr b => exact ⟨b,mem_univ _,Option.some.inj hk⟩
      | inl c => exact (hn (congrArg Sum.inl ((Option.some.inj hj).trans
          (Option.some.inj hk).symm))).elim
  rintro ⟨b,_,rfl⟩
  exact ⟨.inl (e b),mem_univ _,.inr b,mem_univ _,by simp,rfl,rfl⟩

theorem count_copies [Fintype I] [Fintype B] (e : B ↪ I) :
    (aliases (double e) univ).card = Fintype.card B := by
  rw [copied,card_image_of_injective _ e.injective,card_univ]

namespace Scan

theorem exact_path (e : B ↪ I) (L : List I) (z : B ⊕ Bool) :
    (double e).trace (path L z) = L ++ Sum.elim (fun b => [e b]) (fun _ => []) z := by
  induction L with
  | nil => cases z <;> rfl
  | cons i l ih =>
    change i :: (double e).trace (path l z) = i :: _
    rw [ih]; rfl

theorem single (e : B ↪ I) (hl : L.Nodup) (z : B ⊕ Bool) :
    Wiring.repeats ((double e).trace (path L z)) ≤ 1 := by
  rw [exact_path,Wiring.repeats]
  cases z with
  | inr d => simp [List.toFinset_card_of_nodup hl]
  | inl b =>
    have hh : L.toFinset ⊆ (L ++ [e b]).toFinset := by simp
    have hc := card_le_card hh
    rw [List.toFinset_card_of_nodup hl] at hc
    simp only [Sum.elim_inl,List.length_append,List.length_singleton]
    omega

theorem cost (s : Scan I B A) (hl : L.Nodup) (e : B ↪ I) (w : Bits (I ⊕ B))
    {l z} (ht : Halt (s.program L) w (s.program L).start l z) :
    l.Nodup ∧ Wiring.repeats ((double e).trace l) ≤ 1 := by
  rw [(ht.unique (s.history L w)).1]
  exact ⟨once hl _,single e hl _⟩

end Scan

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
