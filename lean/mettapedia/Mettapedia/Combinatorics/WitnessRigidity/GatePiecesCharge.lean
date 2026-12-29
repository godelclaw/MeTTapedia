import Mettapedia.Combinatorics.WitnessRigidity.GatePiecesStep

/-!
# Charge completed gate pairs to disjoint increments of their scopes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GatePieces
open Finset DynamicCover
open scoped Classical

noncomputable section

variable {I H : Type*} {k s b : ℕ} {D : DAG I H k} {x : I → Bool}
variable {g h t : H} {L R : List (H × H)} {i : I}

structure Partial (D : DAG I H k) (s : ℕ) (g : H) (x : I → Bool)
    (L : List (H × H)) : Prop where
  steps : Steps D s x L
  within : foot D L ⊆ D.scope g
  spent : (s+1) * L.length ≤ (foot D L).card
  left : (region D g L).card ≤ s
  last : Pass D x L g g

/-- A choice spanning a large gap can charge the whole gap even though
its test needs only the smaller child's residual region. -/
theorem finish (hstep : Steps D s x L) (hin : foot D L ⊆ D.scope g)
    (hcost : (s+1) * L.length ≤ (foot D L).card)
    (hsub : D.scope h ⊆ D.scope g) (ht : (region D h L).card ≤ 2*s)
    (hp : Pass D x L g h) : ∃ T, Partial D s g x T := by
  by_cases hs : (region D g L).card ≤ s
  · refine ⟨L,hstep,hin,hcost,hs,?_⟩
    exact fun z he => hp z fun i hi => he i (sdiff_subset_sdiff hsub (Subset.refl _) hi)
  have he : foot D ((g,h) :: L) = D.scope g := by
    rw [foot,union_eq_left.mpr hin]
  refine ⟨(g,h) :: L,?_,he.le,?_,?_,?_⟩
  · rw [Steps]
    exact ⟨hsub,ht,hp,hstep⟩
  · rw [he,List.length_cons,Nat.mul_succ]
    have hu := card_sdiff_add_card_eq_card hin
    unfold region at hs
    omega
  · simp [region,he]
  · exact fun z _ hr => hr (g,h) (by simp)

theorem leaf (hs : k ≤ 2*s) (hl : (D.scope g).card ≤ k)
    (hr : Reads (D.scope g) (D.yes g)) (hy : D.yes g x) :
    ∃ T, Partial D s g x T := by
  apply finish (h := g) (L := []) (by simp [Steps]) (by simp [foot])
    (by simp) (Subset.refl _) ((card_le_card region_sub).trans (hl.trans hs))
  intro z he _
  exact hr x z (by simpa [region,foot] using he) hy

theorem Partial.choose (hh : Partial D s h x L) (hs : D.scope h ⊆ D.scope g)
    (hu : ∀ z, D.yes h z → D.yes g z) : ∃ T, Partial D s g x T := by
  exact finish hh.steps (hh.within.trans hs) hh.spent hs (hh.left.trans (by omega))
    (fun z he hr => hu z (hh.last z he hr))

end

end Mettapedia.Combinatorics.WitnessRigidity.GatePieces
