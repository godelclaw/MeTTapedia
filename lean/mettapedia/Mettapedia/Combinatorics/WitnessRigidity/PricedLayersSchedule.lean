import Mettapedia.Combinatorics.WitnessRigidity.PricedLayersStep

/-!
# Exact decomposition into a sequence of private families at unchanged prices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Priced.Layers
open Finset
open scoped Classical

noncomputable section

variable {W X P B : Type*} [Preorder P] [AddCommMonoid B] [LinearOrder B]
variable [IsOrderedCancelAddMonoid B] [ExistsAddOfLE B]
variable {R : W → X → Prop} {p : W → X → P} {S T U : Finset W}
variable {w v : W → B} {b c a : B}

abbrev Batch (W B : Type*) := Finset W × B

def contribution (D : List (Batch W B)) (z : W) :=
  (D.map (fun d => piece d.1 d.2 z)).sum

def time (D : List (Batch W B)) := (D.map Prod.snd).sum

def Schedule (R : W → X → Prop) (p : W → X → P) (S : Finset W) (D : List (Batch W B)) :=
  (∀ d ∈ D, d.1 ⊆ S ∧ 0 < d.2 ∧ Private R p d.1) ∧
  D.Pairwise (fun i j => Covers R p j.1 i.1)

theorem schedule (hw : Positive w S) (h : Light R p S w b) (hb : 0 ≤ b) :
    ∃ D : List (Batch W B), Schedule R p S D ∧ D.length ≤ S.card ∧ time D ≤ b ∧
      ∀ z, contribution D z = piece S (w z) z := by
  induction S using Finset.strongInductionOn generalizing w b with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h₀|hne
    · subst S
      exact ⟨[],by simp [Schedule],by simp,by simpa [time] using hb,
        fun z => by simp [piece,contribution]⟩
    obtain ⟨T,ht,hc,hp⟩ := private_cover R p S
    obtain ⟨U,v,a,c,hu,ha,hc',rfl,hv,hl,he⟩ := residue hw h hne hc ht
    obtain ⟨D,⟨hs,hd⟩,hm,hb',hg⟩ := ih U hu hv hl hc'
    refine ⟨(T,a)::D,⟨?_,?_⟩,?_,?_,?_⟩
    · intro d h'
      rcases List.mem_cons.mp h' with rfl|h'
      · exact ⟨ht,ha,hp⟩
      exact ⟨(hs d h').1.trans hu.1,(hs d h').2⟩
    · rw [List.pairwise_cons]
      exact ⟨fun d h' => (Covers.of_subset ((hs d h').1.trans hu.1)).trans hc,hd⟩
    · exact Nat.succ_le_of_lt (lt_of_le_of_lt hm (card_lt_card hu))
    · change a + time D ≤ a + c
      exact add_le_add_right hb' _
    · intro z
      change piece T a z + contribution D z = _
      rw [hg]
      by_cases hz : z ∈ S
      · exact (he z hz).symm.trans (ite_eq_left hz).symm
      simp [piece,hz,show z ∉ U from fun he => hz (hu.1 he),
        show z ∉ T from fun he => hz (ht he)]

end

end Mettapedia.Combinatorics.WitnessRigidity.Priced.Layers
