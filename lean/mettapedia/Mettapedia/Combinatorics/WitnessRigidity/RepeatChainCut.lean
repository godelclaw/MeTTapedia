import Mettapedia.Combinatorics.WitnessRigidity.RepeatChainTrace

/-!
# The first time a whole side becomes visible

With at least two letters per owner, the last read completing one
owner must come after a partial signal for that owner. Uniformity
forces the other side to be completely absent at that instant.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
open Finset
open scoped Classical

variable {A : Type*}

noncomputable section

def wide (o : A → Bool) := ∀ b i, ∃ j, o j = b ∧ j ≠ i

def done (o : A → Bool) (R : A → Prop) (b : Bool) :=
  ∀ i, o i = b → R i

def cut (o : A → Bool) (s : List A) :=
  ∃ (b : Bool) (u v : List A), s = u ++ v ∧
    (∀ i, o i = b → i ∈ u) ∧ (∀ i, o i ≠ b → i ∈ v)

variable {o : A → Bool} {s : List A} {R T : A → Prop}

theorem first_full (h : wide o) {i : A} (step : ∀ j, T j → j = i ∨ R j)
    (same : uniform o R) (missing : ¬∃ b, done o R b)
    {b : Bool} (all : done o T b) : ∀ j, o j ≠ b → ¬T j := by
  obtain ⟨r,rule⟩ := same
  obtain ⟨j,hj,ne⟩ := h b i
  have t := (step j (all j hj)).resolve_left ne
  have owner_eq : r = b := by
    by_contra v
    exact missing ⟨b,fun l hl => rule j l (hj ▸ Ne.symm v) (hl ▸ Ne.symm v) t⟩
  subst r
  have hi : o i = b := by
    by_contra v
    refine missing ⟨b,fun k hk => (step _ (all k hk)).resolve_left ?_⟩
    exact fun e => v (e ▸ hk)
  intro k hk tk
  have u := (step _ tk).resolve_left (show k ≠ i from fun e => hk (e ▸ hi))
  exact missing ⟨o k,fun l hl => rule k l hk (hl ▸ hk) u⟩

theorem first_time (h : wide o) (t : Trace o s R) (e : ∃ b, done o R b) :
    ∃ (b : Bool) (u v : List A), s = u ++ v ∧
      (∀ i, o i = b → i ∈ u) ∧ (∀ i, o i ≠ b → R i → i ∈ v) := by
  induction t with
  | start i first =>
    obtain ⟨b,a⟩ := e
    obtain ⟨j,hj,n⟩ := h b i
    exact (n (first _ (a _ hj))).elim
  | @next s R T i t same step ih =>
    by_cases q : ∃ b, done o R b
    · obtain ⟨b,u,v,rfl,l,r⟩ := ih q
      refine ⟨b,u,v ++ [i],by simp,l,?_⟩
      intro j hj tj
      rcases step _ tj with f|g
      · simp [f]
      · exact List.mem_append_left _ (r _ hj g)
    obtain ⟨b,a⟩ := e
    refine ⟨b,s ++ [i],[],by simp,fun j hj => seen (.next i t same step) _ (a _ hj),?_⟩
    intro j hj tj
    exact (first_full h step same q a j hj tj).elim

theorem forcing (h : wide o) (t : detectable o s) : cut o s := by
  obtain ⟨R,g,m⟩ := t
  obtain ⟨b,u,v,e,l,r⟩ := first_time h g ⟨true,fun i _ => m i⟩
  exact ⟨b,u,v,e,l,fun i hi => r i hi (m i)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
