import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphFlip

/-!
# Vertex covers and induced matchings bound the number of filters
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead PortLine TripleCNF SkipLaw SkipLoad SkipEdge SkipTrace RereadGap
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I A : Type*} {n : ℕ} {s : Slots I I n} {G : I → I → Prop}
variable {x : Bits I} {d y : I → Bits A}

variable {K V : Type*} {e : (I → Bits A) → V} {H : Finset (I × I)}

def Covers (G : I → I → Prop) (x : Bits I) (S : Finset I) :=
  ∀ i j, G i j → x i = true → x j = true → i ∈ S ∨ j ∈ S

theorem Covers.colors {S : Finset I} (h : Covers G x S) (hs : Listing s G) :
    Proper (At s x) (fun u : I → Bits A => fun i : S => u i.val) := by
  intro d y hy he
  funext i a
  by_contra hh
  have hn := Ne.symm hh
  obtain ⟨j,hg,hj⟩ := hs.another (hy.2 i a hn)
  rcases h i j hg (marked_of_change hy.1 hn) (marked_of_change hy.1 hj) with hi|hk
  · exact hh (congrFun (congrFun he ⟨i,hi⟩) a)
  exact hj (congrFun (congrFun he ⟨j,hk⟩) a).symm

theorem Covers.upper [Fintype I] [Fintype A] {S : Finset I} (h : Covers G x S)
    (hs : Listing s G) (he : Function.Injective e) :
    ∃ F : (S → Bits A) → Finset V, Anchors (At s x) e F :=
  (h.colors hs).anchors (center s x) he

def Inside (H : Finset (I × I)) (x : Bits I) :=
  ∀ p ∈ H, x p.1 = true ∧ x p.2 = true

theorem Inside.clique [Fintype A] (hi : Inside H x)
    (hg : ∀ i j, G i j → G j i) (hl : ∀ i, ¬ G i i) (h : Induced G H)
    (hs : Listing s G) (y : I → Bits A) :
    Clique (At s x) (univ.image (fun z => column H z y)) := by
  intro _ hd _ hw
  obtain ⟨z,_,rfl⟩ := mem_image.mp hd
  obtain ⟨w,_,rfl⟩ := mem_image.mp hw
  apply hs.locality.accepts _ _ _ _ (PortLine.unique hg hl h y z w)
  apply locked h
  intro p hp
  exact ((mem_sdiff.mp hp).2 (mem_filter.mpr ⟨mem_univ _,hi p.val p.property⟩)).elim

theorem Inside.lower [Fintype A] [Fintype K] (hi : Inside H x)
    (hg : ∀ i j, G i j → G j i) (hl : ∀ i, ¬ G i i) (h : Induced G H)
    (hs : Listing s G) {F : K → Finset V} (ha : Anchors (At s x) e F)
    (he : Function.Injective e) :
    (2 ^ Fintype.card A) ^ H.card ≤ Fintype.card K := by
  obtain ⟨_,hf⟩ := ha.colors (center s x) he
  have hh := hf.lower (hi.clique hg hl h hs (fun _ => origin A))
  rw [card_image_of_injective _ (columns h _)] at hh
  simpa [Bits] using hh

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
