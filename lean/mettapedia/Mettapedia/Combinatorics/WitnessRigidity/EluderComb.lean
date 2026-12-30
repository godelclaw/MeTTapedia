import Mettapedia.Combinatorics.WitnessRigidity.EluderKraft

/-!
# A tree witnessing an underpriced eluder sequence
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Eluder
open Finset Priced
open scoped Classical

noncomputable section

variable {Q : Type*} {P : (Q → Bool) → Prop} {x y : Q → Bool}
variable {S T : Finset Q} {q : Q} {m n d : ℕ}

variable [DecidableEq Q] {t : QueryTree Q Bool Unit d}
variable {E : Finset (Q → Bool)}


theorem scan (S : Finset Q) :
    ∃ (d : ℕ) (t : QueryTree Q Bool Unit d), ∀ x, t.trace x = S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,.done (),fun _ => rfl⟩
  | @insert i S _ ih =>
    obtain ⟨d,t,h⟩ := ih
    exact ⟨d+1,.ask i (fun _ => t),fun x => by rw [QueryTree.trace,h]⟩

def step (q : Q) (b : Bool) (t : QueryTree Q Bool Unit d) : QueryTree Q Bool Unit (d+1) :=
  .ask q (fun a => if a = b then t else .done ())

theorem step_hit {b : Bool} (h : x q = b) :
    (step q b t).trace x = insert q (t.trace x) := by
  simp [step,QueryTree.trace,h]

theorem step_miss {b : Bool} (h : x q ≠ b) :
    (step q b t).trace x = {q} := by
  simp [step,QueryTree.trace,h]

theorem Apart.step {b : Bool} (h : Apart t E)
    (he : ∀ u ∈ E, u q = b) (hy : y q ≠ b) :
    Apart (Eluder.step q b t) (insert y E) := by
  intro u hu' v hv' hh
  have ha := hh q (mem_insert_self ..)
  rcases mem_insert.mp hu' with rfl|hu
  · rcases mem_insert.mp hv' with rfl|hv
    · rfl
    · exact False.elim (hy (ha.trans (he _ hv)))
  rcases mem_insert.mp hv' with rfl|hv
  · exact False.elim (hy (ha.symm.trans (he _ hu)))
  rw [step_hit (he u hu)] at hh
  exact h u hu v hv fun i hi => hh i (mem_insert_of_mem hi)

/-- Stop at each first deviation. Only the continuing branch reads
the rest of the set. The other leaves use up all but the stated mass. -/
theorem Sequence.comb (h : Sequence P x S n) (hx : P x) :
    ∃ (d : ℕ) (t : QueryTree Q Bool Unit d) (E : Finset (Q → Bool)),
      x ∈ E ∧ (∀ y ∈ E, P y) ∧ Apart t E ∧ t.trace x = S ∧
        1 - weight n ≤ ∑ y ∈ E.erase x, weight (t.trace y).card := by
  induction n generalizing P with
  | zero =>
    obtain ⟨d,t,ht⟩ := scan S
    refine ⟨d,t,{x},mem_singleton_self _,by simpa using hx,?_,ht x,by simp⟩
    exact fun _ hu _ hv _ => (mem_singleton.mp hu).trans (mem_singleton.mp hv).symm
  | succ n ih =>
    obtain ⟨i,hi,⟨y,hp,hy⟩,hh⟩ := h
    obtain ⟨d,t,E,he,ha,ht,hs,hw⟩ := ih hh ⟨hx,rfl⟩
    have hu (z) (hz : z ∈ E) := (ha z hz).2
    let a := step i (x i) t
    have hn : y ∉ E := fun h => hy (hu y h)
    refine ⟨d+1,a,insert y E,mem_insert_of_mem he,?_,ht.step hu hy,?_,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact hp
      exact (ha _ hz).1
    · unfold a
      rw [step_hit rfl,hs,insert_eq_of_mem hi]
    · have hne : x ≠ y := fun h => hy (congrFun h.symm i)
      rw [erase_insert_of_ne hne.symm, sum_insert (fun h => hn (mem_of_mem_erase h))]
      have hz : (a.trace y).card = 1 := by rw [show a.trace y = {i} from step_miss hy,card_singleton]
      rw [hz,weight_succ]
      have hv : (∑ z ∈ E.erase x, weight (t.trace z).card) / 2 ≤
          ∑ z ∈ E.erase x, weight (a.trace z).card := by
        rw [div_eq_mul_inv,sum_mul]
        refine sum_le_sum fun z hz => ?_
        rw [← div_eq_mul_inv,← weight_succ,weight_le,show a.trace z = insert i (t.trace z) from
          step_hit (hu _ (mem_of_mem_erase hz))]
        exact card_insert_le ..
      have ho : weight 1 = 1/2 := by simp [weight]
      linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.Eluder
