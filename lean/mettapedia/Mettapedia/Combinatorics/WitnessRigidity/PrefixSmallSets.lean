import Mettapedia.Combinatorics.WitnessRigidity.PrefixEdit
import Mettapedia.Combinatorics.WitnessRigidity.ReplicationPrefix
import Mettapedia.Combinatorics.WitnessRigidity.IsolationSmallSets

/-!
# Every small prescribed solution set is realizable in a prefix description
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula
open Finset CrossRead LabelCover ProbeProjection.Rows Isolation SkipProgram
open scoped Classical

noncomputable section


variable {K Y R : Type*} [Fintype Y] {F : K → Finset (Bits Y)}
variable {e : Tag Y ↪ Bits R} {b n : ℕ}

theorem finite_realization (e : Tag Y ↪ Bits R) (hb : finiteSize (Fintype.card Y) n ≤ b)
    (S : Finset (Bits Y)) (hs : S.card ≤ n) :
    ∃ z, dom e b z ∧ ∀ y, sat e b z y ↔ y ∈ S := by
  obtain ⟨a,ha,he⟩ := finite_test hs
  exact ⟨a.code e b,⟨a,ha.trans hb,rfl⟩,fun y => (sat_code (ha.trans hb) e y).trans (he y)⟩

theorem finite_valid (h : Valid (sat e b) F) (hb : finiteSize (Fintype.card Y) n ≤ b) :
    IsolatesSmall F n := by
  apply h.small
  intro S hs
  obtain ⟨z,_,he⟩ := finite_realization e hb S hs
  exact ⟨z,he⟩

theorem finite_selector {Q : Type} {M : Machine (Address b R) Q}
    {out : Q → K} {r : ℕ}
    (h : Replication.Solves M out (dom e b) (sat e b) F r)
    (hb : finiteSize (Fintype.card Y) n ≤ b) :
    IsolatesSmall F n := by
  intro S hs hh
  obtain ⟨z,hz,he⟩ := finite_realization e hb S hh
  obtain ⟨y,hy⟩ := hs
  obtain ⟨_,u,_,hk,_⟩ := h z hz ⟨y,(he _).mpr hy⟩
  rw [show sat e b z = (fun z => z ∈ S) by ext;exact he _] at hk
  exact ⟨out u,success_card.mp hk⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula
