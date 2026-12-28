import Mettapedia.Combinatorics.WitnessRigidity.TripleTests
import Mettapedia.Combinatorics.WitnessRigidity.GapSelection
import Mettapedia.Combinatorics.WitnessRigidity.TripleSlots

/-!
# Compiling all the edge restrictions to local observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TripleCNF
open Finset CrossRead ProbeProjection SkipLaw RereadGap SkipSparse SkipLoad
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {G : I → I → Prop} {r m D : ℕ}

abbrev EdgeBit (G : I → I → Prop) (r : ℕ) := ↥(arcs G) × Fin r

def incident (G : I → I → Prop) (i : I) :=
  (univ : Finset ↥(arcs G)).filter fun a => a.val.1 = i ∨ a.val.2 = i

def localBits (G : I → I → Prop) (r : ℕ) (i : I) : Finset (EdgeBit G r) :=
  (incident G i) ×ˢ univ

theorem mem_local {i : I} {a : ↥(arcs G)} {j : Fin r} :
    (a,j) ∈ localBits G r i ↔ a.val.1 = i ∨ a.val.2 = i := by
  simp [localBits,incident]

theorem arc_bound (hd : ∀ i, (nb G i).card ≤ 100) : (arcs G).card ≤ 100 * Fintype.card I := by
  simpa [countTo,between] using cap hd univ univ

theorem local_bound (hs : ∀ i j, G i j → G j i) (hd : ∀ i, (nb G i).card ≤ 100)
    (r : ℕ) (i : I) : (localBits G r i).card ≤ 200 * r := by
  have hp : Sparse G 0 := by
    refine ⟨hs,hd,fun S h => ?_⟩
    have := cap hd S S
    omega
  have hh : (incident G i).card ≤ (touches G {i}).card := by
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro a ha
    exact mem_filter.mpr ⟨a.property,by simpa only [mem_singleton] using (mem_filter.mp ha).2⟩
  have hb : (incident G i).card ≤ 200 := hh.trans (by simpa using touch_bound hp {i})
  rw [localBits,card_product,card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ hb

def flat (y : Labels G (Word r)) : Bits (EdgeBit G r) := fun b => y b.1 b.2

def bundle (y : Bits (EdgeBit G r)) : Labels G (Word r) := fun a j => y (a,j)

theorem flat_injective : Function.Injective (flat (G := G) (r := r)) :=
  Function.LeftInverse.injective (g := bundle) (fun _ => rfl)

variable {s : Slots I (EdgeBit G r) m}

theorem agrees (h : Observes s (localBits G r)) (x : Bits I) (y d : Labels G (Word r)) :
    respects s (flat d) x (flat y) ↔
      restriction G (Word r) x y = restriction G (Word r) x d := by
  rw [restriction_eq]
  constructor
  · intro h' a ha
    funext j
    rcases ha with hl|hr
    · exact (h.eq_iff _ _ _).mp (h' _ hl) (a,j) (mem_local.mpr (.inl rfl))
    · exact (h.eq_iff _ _ _).mp (h' _ hr) (a,j) (mem_local.mpr (.inr rfl))
  · intro h' i hi
    apply (h.eq_iff _ _ _).mpr
    rintro ⟨a,j⟩ ha
    apply congrFun (h' a _) j
    rcases mem_local.mp ha with hl|hr
    · exact .inl (by rw [hl,hi])
    · exact .inr (by rw [hr,hi])

theorem grid_models (h : Observes s (localBits G r)) (x : Bits I) (d : Labels G (Word r)) :
    models (instanceGrid s (flat d) x) =
      fiber (restriction G (Word r)) (encode s ∘ flat) d x := by
  ext z
  rw [instance_iff]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨bundle u,(agrees h x _ _).mp hu,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨flat y,(agrees h x _ _).mpr hy,rfl⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.TripleCNF
