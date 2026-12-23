import Mettapedia.Combinatorics.WitnessRigidity.ContingentCountdown

/-!
# The two inequalities for a countdown move

The least active action makes every unfinished reply strictly smaller.
For every earlier face and every action, at least one reply can still
contain a face at or beyond that earlier face. The order used in both
statements is independent of the reports.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
open _root_.Colex Finset
variable {I C : Type*} [LinearOrder I] [Fintype I] {r : I → C → Prop}
  {s t : Finset I}

theorem decrease (r : I → C → Prop) (h : s.Nonempty) (o : Option C) :
    (game r).wins ((game r).post (states s) (s.min' h) o) 0 ∨
    ∃ t ∈ faces r, toColex t < toColex s ∧
      (game r).post (states s) (s.min' h) o = states t := by
  cases o with
  | none => exact .inl (done ..)
  | some c =>
    rcases covered r (states s) (s.min' h) (some c) with ok | ⟨t,ht,eq⟩
    · exact .inl ok
    change _ = states t at eq
    have how : ∀ y ∈ t, ∃ x ∈ s, falls x (s.min' h) y := by
      intro y hy
      exact (reply.mp (eq.symm ▸ (present.mpr hy : some y ∈ states t))).1
    refine .inr ⟨t,ht,?_,eq⟩
    apply Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt.mpr
    refine ⟨s.min' h,s.min'_mem h,?_,?_⟩
    · intro hm
      obtain ⟨x,hx,hx'⟩ := how _ hm
      rcases hx' with ⟨ne,e⟩ | ⟨lt,_⟩ | ⟨_,lt⟩
      · exact ne e.symm
      · exact (s.min'_le x hx).not_gt lt
      · exact lt_irrefl _ lt
    · intro y hy out
      obtain ⟨x,hx,hx'⟩ := how _ hy
      rcases hx' with ⟨_,rfl⟩ | ⟨lt,_⟩ | ⟨_,lt⟩
      · exact (out hx).elim
      · exact ((s.min'_le x hx).not_gt lt).elim
      · exact lt

theorem delay (hs : s ∈ faces r) (ht : t ∈ faces r) (lt : toColex t < toColex s) (a : I) :
    ∃ u ∈ faces r, toColex t ≤ toColex u ∧
      ∃ c, states u ⊆ (game r).post (states s) a (some c) := by
  obtain ⟨ne,same⟩ := mem_faces.mp hs
  by_cases good : a = s.min' ne
  · have mem : a ∈ s := good.symm ▸ s.min'_mem ne
    obtain ⟨j,hj,out,below⟩ := Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt.mp lt
    by_cases cut : j = a
    · subst j
      refine ⟨t,ht,le_rfl,reply_includes (mem_faces.mp ht).2 ?_⟩
      intro y hy
      by_cases inside : y ∈ s
      · exact ⟨y,inside,.inl ⟨fun e => out (e ▸ hy),rfl⟩⟩
      exact ⟨a,mem,.inr (.inr ⟨rfl,below _ hy inside⟩)⟩
    have small : a < j := lt_of_le_of_ne (good.symm ▸ s.min'_le _ hj) (Ne.symm cut)
    have ha : s.erase a ∈ faces r :=
      subface hs (erase_subset ..) ⟨j,mem_erase.mpr ⟨cut,hj⟩⟩
    refine ⟨s.erase a,ha,?_,reply_includes (mem_faces.mp ha).2 ?_⟩
    · apply le_of_lt
      apply Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt.mpr
      refine ⟨j,mem_erase.mpr ⟨cut,hj⟩,out,?_⟩
      intro y hy gone
      by_cases e : y = a
      · exact e.symm ▸ small
      exact below _ hy (fun i => gone (mem_erase.mpr ⟨e,i⟩))
    · intro y hy
      exact ⟨y,(mem_erase.mp hy).2,.inl ⟨(mem_erase.mp hy).1,rfl⟩⟩
  · refine ⟨s,hs,lt.le,reply_includes same ?_⟩
    intro y hy
    by_cases e : y = a
    · subst y
      exact ⟨s.min' ne,s.min'_mem ne,
        .inr (.inl ⟨lt_of_le_of_ne (s.min'_le _ hy) (Ne.symm good),rfl⟩)⟩
    exact ⟨y,hy,.inl ⟨e,rfl⟩⟩

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
