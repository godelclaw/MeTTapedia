import Mettapedia.Combinatorics.WitnessRigidity.RepeatChainHandoff

/-!
# Exact feasibility for a fixed split, including repeated reads

When one side is a singleton, the other side can infer its truth on
all positive inputs for which its own literals are silent. Thus the
single-input tests characterize full one-party colourability.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
open Finset
open scoped Classical

variable {A : Type*}

noncomputable section

variable {o : A → Bool} {s : List A}

theorem narrow {i : A} (u : List A) (h : covers (i :: u))
    (other : ∀ j k, o j ≠ o i → o k ≠ o i → j = k) : works o (i :: u) := by
  let q := fun j : A => fun x : Input A =>
    if o j = o i then x j else decide (silent o (o i) x)
  have read (j : A) : reads o (o i) (q j) := by
    intro x y g
    by_cases v : o j = o i
    · simp [q,v,g j v]
    · simp [q,v,silence g]
  have lic (j : A) (x : Input A) (pos : positive x) (t : q j x = true) : x j = true := by
    by_cases v : o j = o i
    · simpa [q,v] using t
    obtain ⟨k,hk⟩ := pos
    have a : silent o (o i) x := by simpa [q,v] using t
    have d : o k ≠ o i := fun e => a k e hk
    rw [other j k v d]
    exact hk
  obtain ⟨p,m,_,l,r⟩ := gather (Build.start (o := o) i) (lit_reads o i) u q read lic
  refine ⟨p,m,?_⟩
  intro x pos
  by_cases a : silent o (o i) x
  · obtain ⟨j,hj⟩ := pos
    have v : o j ≠ o i := fun e => a j e hj
    have jmem := (List.mem_cons.mp (h j)).resolve_left (fun g => v (congrArg o g))
    exact r x j jmem (by simp [q,v,a])
  unfold silent at a
  push Not at a
  obtain ⟨j,hj,t⟩ := a
  rcases List.mem_cons.mp (h j) with e|e
  · subst j
    exact l x t
  · exact r x j e (by simp [q,hj,t])

theorem thin (h : covers s) (ne : s ≠ []) (small : ¬wide o) : works o s := by
  obtain ⟨i,u,rfl⟩ := List.exists_cons_of_ne_nil ne
  unfold wide at small
  push Not at small
  obtain ⟨b,j,t⟩ := small
  by_cases a : o i = b
  · have : Nonempty A := ⟨i⟩
    refine ordered ⟨b,[i],u,rfl,?_,?_⟩
    · intro k e
      exact List.mem_singleton.mpr ((t _ e).trans (t _ a).symm)
    · exact fun k e => (List.mem_cons.mp (h k)).resolve_left (fun z => e (z ▸ a))
  have g (k : A) (v : o k ≠ o i) : o k = b := by
    cases b <;> cases f : o i <;> simp_all
  exact narrow u h (fun k l v w => (t _ (g _ v)).trans (t _ (g _ w)).symm)

theorem criterion : works o s ↔ covers s ∧ s ≠ [] ∧ (wide o → cut o s) := by
  constructor
  · intro h
    obtain ⟨c,n⟩ := necessary (observes h)
    exact ⟨c,n,fun e => forcing e (observes h)⟩
  rintro ⟨c,n,e⟩
  by_cases v : wide o
  · obtain ⟨i,_⟩ := List.exists_mem_of_ne_nil s n
    have : Nonempty A := ⟨i⟩
    exact ordered (e v)
  · exact thin c n v

theorem pulse_iff : detectable o s ↔ works o s := by
  refine ⟨fun h => criterion.mpr ⟨(necessary h).1,(necessary h).2,fun e => forcing e h⟩,observes⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
