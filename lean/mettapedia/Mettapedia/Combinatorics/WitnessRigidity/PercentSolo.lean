import Mettapedia.Combinatorics.WitnessRigidity.PercentStarPrice
import Mettapedia.Combinatorics.WitnessRigidity.PercentCensus

/-!
# A nonlive site without a second active neighbor pays for at most one such edge per orientation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipEdge SkipSparse SkipLoad
open scoped Classical

noncomputable section

variable {I B : Type*} [Fintype I] [Fintype B] {G : I → I → Prop} {k : ℕ}
variable {A K T S : Finset I} {D : B → Finset I} {i j : I} {p : I × I}
variable {d : B → Block I} {x : Bits I} {side : I → Bool} {a c : B} {t : Bool}

def activeGroup (x : Bits I) (S : Finset I) := S.filter fun i => x i = true

def forked (G : I → I → Prop) (x : Bits I) (S : Finset I) := S.filter (Crowded G x)

def solo (G : I → I → Prop) (x : Bits I) (S : Finset I) :=
  (otherGroup G x S).filter fun i => ¬ Crowded G x i

omit [Fintype I] [Fintype B] in
theorem fork_split (G : I → I → Prop) (x : Bits I) (S : Finset I) :
    (forked G x S).card + (solo G x S).card = (otherGroup G x S).card := by
  have he : forked G x S = (otherGroup G x S).filter (Crowded G x) := by
    ext i
    simp only [forked,otherGroup,mem_filter]
    refine ⟨?_,fun h => ⟨h.1.1,h.2⟩⟩
    rintro ⟨hh,hc⟩
    refine ⟨⟨hh,?_⟩,hc⟩
    intro hl
    obtain ⟨j,_,_,hj,_,he,_⟩ := hc
    exact Bool.false_ne_true ((hl.2 _ hj).symm.trans he)
  rw [he,solo,card_filter_add_card_filter_not]

def points (G : I → I → Prop) (x : Bits I) (S : Finset I) :=
  (arcs G).filter fun p => p.1 ∈ solo G x S ∧ x p.2 = true

omit [Fintype B] in
theorem points_le (G : I → I → Prop) (x : Bits I) (S : Finset I) :
    (points G x S).card ≤ (solo G x S).card := by
  apply card_le_card_of_injOn Prod.fst (fun _ hp => (mem_filter.mp hp).2.1)
  rintro ⟨i,j⟩ hp ⟨u,v⟩ hq (h : i = u)
  subst u
  obtain ⟨he,hs,hj⟩ := mem_filter.mp hp
  obtain ⟨he',_,hv⟩ := mem_filter.mp hq
  have hh : ¬Crowded G x i := (mem_filter.mp hs).2
  exact Prod.ext rfl (Classical.byContradiction fun hn => hh ⟨j,v,hn,mem_arcs.mp he,mem_arcs.mp he',hj,hv⟩)

omit [Fintype B] in
theorem solo_of_clean (hl : ∀ i, ¬ G i i) (hp : SkipEdge.Clean G x p)
    (hi : i ∈ S) (he : G i j) (hj : x j = true)
    (heq : p = (i,j) ∨ p = (j,i)) : (i,j) ∈ points G x S := by
  have hf (u) (hu : G i u) (hx : x u = true) : u = j := by
    have hu' : u ≠ i := by rintro rfl; exact hl _ hu
    by_contra hn
    have hh := hp i u (by rcases heq with rfl|rfl <;> simp [Incident]) hu
      (by rcases heq with rfl|rfl <;> simp [Incident,Ne.symm hu',Ne.symm hn])
    simp [hh] at hx
  refine mem_filter.mpr ⟨mem_arcs.mpr he,mem_filter.mpr
    ⟨mem_filter.mpr ⟨hi,fun hh => Bool.false_ne_true ((hh.2 _ he).symm.trans hj)⟩,?_⟩,hj⟩
  rintro ⟨u,v,hn,hu,hv,hu',hv'⟩
  exact hn ((hf _ hu hu').trans (hf _ hv hv').symm)

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
