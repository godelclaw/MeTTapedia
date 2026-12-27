import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Two short paths between the same vertices coincide
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ShortHinge
open SimpleGraph SimpleGraph.Walk
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y z u v : V} {g : ℕ}

noncomputable section

/-- The sum of the lengths is the relevant budget. -/
theorem equal (hg : g ≤ G.egirth) {p q : G.Walk x y}
    (hp : p.IsPath) (hq : q.IsPath) (h : p.length + q.length < g) : p = q := by
  by_contra hn
  obtain ⟨_,_,_,c,hc,hle⟩ := hp.exists_isCycle_length_le_add_of_ne hq hn
  have hh : (g : ℕ∞) ≤ c.length := hg.trans hc.egirth_le_length
  exact (not_lt_of_ge (Nat.cast_le.mp hh)) (hle.trans_lt h)

theorem together {p : G.Walk z x} {q : G.Walk z y}
    (hp : p.IsPath) (hq : q.IsPath)
    (h : ∀ a ∈ p.support, a ∈ q.support → a = z) :
    (p.reverse.append q).IsPath := by
  rw [isPath_def,support_append,List.nodup_append']
  refine ⟨hp.reverse.support_nodup,hq.support_nodup.tail,?_⟩
  intro a ha hb
  rw [support_reverse,List.mem_reverse] at ha
  have hd : (z :: q.support.tail).Nodup := by rw [cons_tail_support]; exact hq.support_nodup
  have e := h a ha (List.mem_of_mem_tail hb)
  exact hd.notMem (e ▸ hb)

/-- Exact branch point on a third path, including the distance of the
meeting point from the third vertex. All three paths can be nonminimal. -/
theorem branch (hg : g ≤ G.egirth) {p : G.Walk z x} {q : G.Walk z y} {r : G.Walk x y}
    (hp : p.IsPath) (hq : q.IsPath) (hr : r.IsPath)
    (h : r.length + p.length + q.length < g) :
    ∃ (i : ℕ) (s : G.Walk z (r.getVert i)), i ≤ r.length ∧
      p.length = i + s.length ∧ q.length + i = r.length + s.length := by
  induction hs : p.length using Nat.strongRec generalizing z with
  | ind n ih =>
    by_cases hw : ∃ w ∈ p.support, w ∈ q.support ∧ w ≠ z
    · obtain ⟨w,hw,hw',hne⟩ := hw
      have ep := congrArg Walk.length (p.take_spec hw)
      have eq := congrArg Walk.length (q.take_spec hw')
      rw [length_append] at ep eq
      have ew := equal hg (hp.takeUntil hw) (hq.takeUntil hw') (by omega)
      have le := length_dropUntil_lt_length hw hne
      obtain ⟨i,s,hi,hl,hr'⟩ := ih _ (by rw [← hs]; exact le)
        (hp.dropUntil hw) (hq.dropUntil hw') (by omega) rfl
      refine ⟨i,(p.takeUntil w hw).append s,hi,?_,?_⟩
      · rw [length_append]; omega
      · rw [length_append,ew]; omega
    · push Not at hw
      have he := equal hg hr (together hp hq hw) (by rw [length_append,length_reverse]; omega)
      have hb : r.getVert p.length = z := by
        rw [he,getVert_append,length_reverse,ite_eq_right (lt_irrefl _),Nat.sub_self,getVert_zero]
      have hr' : r.length = p.length + q.length := by rw [he,length_append,length_reverse]
      refine ⟨p.length,(nil : G.Walk z z).copy rfl hb.symm,by omega,?_,?_⟩
      all_goals simp [hr',Nat.add_comm,hs]

end

end Mettapedia.Combinatorics.WitnessRigidity.ShortHinge
