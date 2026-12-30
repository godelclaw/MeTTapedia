import Mettapedia.Combinatorics.WitnessRigidity.PortLineShift

/-!
# Local sufficient conditions for realizing all induced matching faces
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PortLine
open Finset CrossRead SkipLaw SkipTrace SkipEdge SkipLoad RereadGap
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I A : Type*} {G : I → I → Prop} {H : Finset (I × I)}
variable {i j : I} {x : Bits I}

variable {d u : I → Bits A} {l : ℕ}

def Locked (d : I → Bits A) (x : Bits I) (u : I → Bits A) :=
  ∀ i, x i = false → u i = d i

/-- At each changed bit exactly one neighbor also changed on that bit.
This is a sufficient condition for allowing the change. -/
def Unique (G : I → I → Prop) (d u : I → Bits A) :=
  ∀ i a, u i a ≠ d i a → ∃! j, G i j ∧ u j a ≠ d j a

structure Local (G : I → I → Prop) (R : (I → Bits A) → Bits I → (I → Bits A) → Prop) :
    Prop where
  center : ∀ d x, R d x d
  legal : ∀ d x u, Legal G x → R d x u → u = d
  accepts : ∀ d x u, Locked d x u → Unique G d u → R d x u

def moving (H : Finset (I × I)) (x : Bits I) :=
  univ.filter (fun p : H => x p.val.1 = true ∧ x p.val.2 = true)

theorem locked (h : Induced G H) (y : I → Bits A) {z w : H → Bits A}
    (hw : PrivateFaces.agrees (univ \ moving H x) z w) :
    Locked (column H z y) x (column H w y) := by
  intro i hi
  funext a
  by_contra hn
  obtain ⟨p,hp⟩ := owner hn
  have hh : p ∉ moving H x := by
    intro hm
    obtain ⟨hl,hr⟩ := (mem_filter.mp hm).2
    rcases hp with he|he
    · rw [he,hi] at hl; contradiction
    rw [he,hi] at hr; contradiction
  apply hn
  rw [change,on_edge h p hp,on_edge h p hp,hw p (mem_sdiff.mpr ⟨mem_univ _,hh⟩)]

theorem unique (hs : ∀ i j, G i j → G j i) (hl : ∀ i, ¬ G i i) (h : Induced G H)
    (y : I → Bits A) (z w : H → Bits A) : Unique G (column H z y) (column H w y) := by
  intro i a hi
  obtain ⟨p,hp⟩ := owner hi
  obtain ⟨j,hj,hij,hk⟩ := mate hs hl h p hp
  refine ⟨j,⟨hij,?_⟩,?_⟩
  · intro he
    apply hi
    rw [change,on_edge h p hp,on_edge h p hp]
    rwa [change,on_edge h p hj,on_edge h p hj] at he
  intro k hg
  obtain ⟨q,hq⟩ := owner hg.2
  have he : p = q := Subtype.ext (h.isolated p.property q.property hp hq hg.1)
  exact hk _ hg.1 (he.symm ▸ hq)

variable {R : (I → Bits A) → Bits I → (I → Bits A) → Prop}

theorem Local.matching (hr : Local G R) (hs : ∀ i j, G i j → G j i) (hl : ∀ i, ¬ G i i)
    (h : Induced G H) (hm : Large l H.card (moving H x).card) :
    Embeds R (column H) l x := by
  refine ⟨moving H x,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · rwa [Fintype.card_coe]
  exact fun b z w hw => hr.accepts _ _ _ (locked h b (by simpa [PrivateFaces.agrees] using hw)) (unique hs hl h b z w)

end

end Mettapedia.Combinatorics.WitnessRigidity.PortLine
