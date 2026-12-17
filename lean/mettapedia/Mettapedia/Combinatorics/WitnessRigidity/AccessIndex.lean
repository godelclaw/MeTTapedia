import Mettapedia.Combinatorics.WitnessRigidity.AccessMembership

/-!
# Sharp cost of the full response as a function of advice

One public probe suffices once the advice has selected an address.
Forcing the entire response function can cost the sum of the degrees
of all addressed cells, even for disjoint conjunctions.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Access

open Observation

abbrev Address (d : ℕ) := Fin d → Bool

theorem index_tree {J H : Type*} (d : ℕ) (f : Address d → J) (g : H → Address d) :
    ∃ t : Tree J H Bool, t.depth = d+1 ∧ t.probes = 1 ∧
      ∀ z h, t.eval z h = z (f (g h)) := by
  induction d with
  | zero =>
    let a : Address 0 := fun _ => false
    refine ⟨.cell (f a) (.leaf true) (.leaf false),rfl,rfl,fun z h => ?_⟩
    simp [Tree.eval,show g h = a from Subsingleton.elim _ _]
  | succ d ih =>
    have sub (b : Bool) := ih (fun a => f (Fin.cons (α := fun _ => Bool) b a))
      (fun h => Fin.tail (g h))
    obtain ⟨t,td,tp,te⟩ := sub true
    obtain ⟨u,ud,up,ue⟩ := sub false
    refine ⟨.test (fun h => g h 0) t u,by simp [Tree.depth,td,ud],
      by simp [Tree.probes,tp,up],fun z h => ?_⟩
    have e := Fin.cons_self_tail (g h)
    cases hg : g h 0 <;> rw [hg] at e <;> simp [Tree.eval,hg,te,ue,e]

theorem isolate_top {I K : Type*} [Field K] [Fintype I] [DecidableEq I]
    {Y : Type*} {f : Finset I → Y} {n : ℕ}
    (iso : ∀ x, f x = f univ → x = univ)
    (cert : Local (bits K (id : Finset I → _)) n f) : Fintype.card I ≤ n := by
  obtain ⟨p,hp,nz,fix⟩ := cert univ
  by_contra! h
  have eq := power_id.mp hp univ (by simpa using h)
  rw [sum_eq_single univ] at eq
  · exact mul_ne_zero (by simp) nz eq
  · intro x _ ne
    rw [by_contra (p := p x = 0) (fun u => ne (iso _ (fix x u))),mul_zero]
  · simp

def segment {d e : ℕ} (a : Address d) : Finset (Address d × Fin e) :=
  (univ : Finset (Fin e)).map ⟨fun i => (a,i),fun _ _ h => (Prod.mk.inj h).2⟩

def pages {d e : ℕ} (x : Finset (Address d × Fin e)) (a : Address d) : Bool :=
  decide (segment a ⊆ x)

theorem index_sharp (K : Type*) [Field K] (d e : ℕ) :
    ∃ t : Tree (Address d) (Address d) Bool, t.depth = d+1 ∧ t.probes = 1 ∧
      (∀ j, (fun x => if pages x j then (1:K) else 0) ∈
        power (bits K (id : Finset (Address d × Fin e) → _)) e) ∧
      ∀ n, Local (bits K (id : Finset (Address d × Fin e) → _)) n
        (fun x h => t.eval (pages x) h) ↔ 2^d*e ≤ n := by
  obtain ⟨t,td,tp,te⟩ := index_tree d id id
  have cheap (a : Address d) : (fun x => if pages x a then (1:K) else 0) ∈
      power (bits K (id : Finset (Address d × Fin e) → _)) e := by
    have f (x : Finset (Address d × Fin e)) :
        (if pages x a then (1:K) else 0) = monomial K (segment a) x := by
      by_cases m : segment a ⊆ x <;> simp [pages,monomial,m]
    simp_rw [f]
    simpa [segment] using read_monomial K (id : Finset (Address d × Fin e) → _) (segment a)
  refine ⟨t,td,tp,cheap,fun n => ⟨fun cert => ?_,fun le => ?_⟩⟩
  · have iso : ∀ x : Finset (Address d × Fin e), (fun h => t.eval (pages x) h) =
        (fun h => t.eval (pages (e := e) univ) h) → x = univ := by
      intro x eq
      apply eq_univ_of_forall
      rintro ⟨a,i⟩
      have m : segment a ⊆ x := by simpa [te,pages] using congrFun eq a
      exact m (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
    simpa [Address,Fintype.card_fun] using isolate_top iso cert
  refine (t.chart (c := pages) (e := e) ?_).mono
    ((Nat.mul_le_mul_right _ (t.visits_le td.le)).trans le)
  intro j
  have p := Local.binary (cheap j) (fun x => by split <;> simp)
  exact p.post (fun x y eq => by simpa using (congrArg (· = (1:K)) eq).to_iff)

end Mettapedia.Combinatorics.WitnessRigidity.Access
