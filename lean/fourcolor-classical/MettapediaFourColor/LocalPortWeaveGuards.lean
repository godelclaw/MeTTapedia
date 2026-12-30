import MettapediaFourColor.LocalPortWeaveBranch

/-!
# What can stop a single new colour on a conflict path
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Weave
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor Push
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {A : W → Ink → Prop}
  {i j k : W} {S T : Finset W} {n : ℕ}
variable {c : Ink}

theorem guard_fail :
    ¬ guard H A i c j (p j) ↔
      (j ≠ i ∧ ¬ A j (p j)) ∨ H.Adj i j ∧ c = p j := by
  constructor
  · intro no
    have d : j ≠ i := fun e => no (fun h => (h e).elim)
    by_cases h : A j (p j)
    · by_cases e : H.Adj i j
      · exact .inr ⟨e,by_contra fun m => no (fun _ => ⟨h,fun _ => m⟩)⟩
      exact (no (fun _ => ⟨h,fun v => (e v).elim⟩)).elim
    exact .inl ⟨d,h⟩
  rintro (⟨d,h⟩|⟨e,t⟩) g
  · exact h (g d).1
  exact (g e.ne.symm).2 e t

/-- All four kinds of obstruction after fixing one extra colour.
The last is a return between two neighbours, with no end at an
original demand. All paths here avoid the chosen site. -/
def Stops (H : SimpleGraph W) (p q : W → Ink) (A : W → Ink → Prop) (i : W) (c : Ink) :=
  ∃ j k, From (drop H i) p q j k ∧
   (((j ≠ i ∧ ¬A j (p j)) ∧ (k ≠ i ∧ ¬A k (q k))) ∨
    ((j ≠ i ∧ ¬A j (p j)) ∧ (H.Adj i k ∧ c = q k)) ∨
    ((H.Adj i j ∧ c = p j) ∧ (k ≠ i ∧ ¬A k (q k))) ∨
    ((H.Adj i j ∧ c = p j) ∧ (H.Adj i k ∧ c = q k)))

theorem stops_iff :
    Stops H p q A i c ↔ ∃ T, Blocked (drop H i) p q (guard H A i c) T := by
  constructor
  · rintro ⟨j,k,path,r⟩
    obtain ⟨T,h⟩ := thread_of_path path
    refine ⟨T,j,k,?_,?_,h⟩
    · rw [guard_fail]
      tauto
    rw [guard_fail]
    tauto
  rintro ⟨T,j,k,a,b,path⟩
  rw [guard_fail] at a b
  exact ⟨j,k,path.path,by tauto⟩

theorem one_iff (a : Vertex.Proper H p) (b : Vertex.Proper H q)
    (conflict : Blocked H p q A S) :
    Within H p q A 1 ↔ ∃ i ∈ S, ∃ c, Outside p q i c ∧ A i c ∧ ¬Stops H p q A i c := by
  rw [branch (n := 0) conflict]
  simp_rw [zero_iff (drop_ok a) (drop_ok b),stops_iff,not_exists]

/-- Every common interception site is sufficient if it has even
one allowed colour absent among its neighbours in both proposals. -/
theorem clear_interception (a : Vertex.Proper H p) (b : Vertex.Proper H q)
    (cut : ∀ T, Blocked H p q A T → i ∈ T)
    (allow : A i c) (clear : ∀ j, H.Adj i j → Outside p q j c) : Within H p q A 1 := by
  apply include_site (n := 0) allow
  rw [zero_iff (drop_ok a) (drop_ok b)]
  rintro T ⟨j,k,u,v,path⟩
  obtain ⟨away,start⟩ := (guard_fail.mp u).resolve_right (fun e => (clear _ e.1).1 e.2)
  obtain ⟨away',finish⟩ := (guard_fail.mp v).resolve_right (fun e => (clear _ e.1).2 e.2)
  have both : Thread H p q j k T ∧ i ∉ T := by
    clear v finish away'
    induction path with
    | start => exact ⟨.start,by simpa using away.symm⟩
    | grow _ e f h =>
      exact ⟨h.1.grow ⟨e.1.2.2,e.2⟩ f,
        fun m => (Finset.mem_insert.mp m).elim (fun w => e.1.2.1 w.symm) h.2⟩
  exact both.2 (cut T ⟨j,k,start,finish,both.1⟩)

end
end FourColor.Augment.Local.Port.Dual.Moment.Weave
