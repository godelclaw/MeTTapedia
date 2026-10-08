import Mettapedia.GraphTheory.Kempe.EarGuard

/-!
# Common blockers for a joint triangle closing

A relation on the old edge retains all compatible witnesses in the piece
already constructed. A new vertex can be added precisely when its colour
is absent from at least one retained pair. Failure therefore means that
each available colour occurs in every pair, not just in a port marginal.

This argument has no bound on the palette or the piece supplying the
relation. The blocker description is exact for this one closing operation;
it is not asserted to preserve later boundary updates.
-/

namespace SimpleGraph.BinaryConstraints.JointTriangle

variable {A : Type*}

def Close (R : A → A → Prop) (U : A → Prop) : Prop :=
  ∃ a b, R a b ∧ ∃ c, U c ∧ c ≠ a ∧ c ≠ b

def Blocks (R : A → A → Prop) (c : A) : Prop :=
  ∀ a b, R a b → c = a ∨ c = b

/-- Failure retains a common obstruction across every joint witness. -/
theorem no_close_iff (R : A → A → Prop) (U : A → Prop) :
    ¬ Close R U ↔ ∀ c, U c → Blocks R c := by
  classical
  constructor
  · intro no c hc a b hab
    by_contra absent
    have ne := not_or.mp absent
    exact no ⟨a,b,hab,c,hc,ne.1,ne.2⟩
  · intro blocked
    rintro ⟨a,b,hab,c,hc,ha,hb⟩
    exact (blocked c hc a b hab).elim ha hb

theorem close_iff_unblocked (R : A → A → Prop) (U : A → Prop) :
    Close R U ↔ ∃ c, U c ∧ ¬ Blocks R c := by
  classical
  constructor
  · rintro ⟨a,b,hab,c,hc,ha,hb⟩
    exact ⟨c,hc,fun blocked => (blocked a b hab).elim ha hb⟩
  · rintro ⟨c,hc,unblocked⟩
    by_contra no
    exact unblocked ((no_close_iff R U).mp no c hc)

/-- More compatible pairs can only remove common blockers. -/
theorem blocks_antitone {R S : A → A → Prop}
    (subset : ∀ a b, R a b → S a b) {c : A} (blocked : Blocks S c) :
    Blocks R c := fun a b hab => blocked a b (subset a b hab)

/-- Two different common blockers force one unordered edge of colours.
This conclusion concerns every retained pair, with its joint witness. -/
theorem two_blockers_iff (R : A → A → Prop) {u v : A} (ne : u ≠ v) :
    (Blocks R u ∧ Blocks R v) ↔
      ∀ a b, R a b → (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  constructor
  · rintro ⟨hu,hv⟩ a b hab
    rcases hu a b hab with ua | ub <;> rcases hv a b hab with va | vb
    · exact (ne (ua.trans va.symm)).elim
    · exact Or.inl ⟨ua.symm,vb.symm⟩
    · exact Or.inr ⟨va.symm,ub.symm⟩
    · exact (ne (ub.trans vb.symm)).elim
  · intro edge
    constructor
    · intro a b hab
      rcases edge a b hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro a b hab
      rcases edge a b hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inr rfl
      · exact Or.inl rfl

/-- Three available colours close any nonempty joint edge relation. -/
theorem close_of_three {R : A → A → Prop} {U : A → Prop}
    (inhabited : ∃ a b, R a b) {u v w : A}
    (hu : U u) (hv : U v) (hw : U w)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) : Close R U := by
  classical
  by_contra no
  have blocked := (no_close_iff R U).mp no
  obtain ⟨a,b,hab⟩ := inhabited
  have edge := (two_blockers_iff R uv).mp ⟨blocked u hu,blocked v hv⟩ a b hab
  rcases edge with ⟨au,bv⟩ | ⟨av,bu⟩
  · exact (blocked w hw a b hab).elim
      (fun h => uw (au.symm.trans h.symm)) (fun h => vw (bv.symm.trans h.symm))
  · exact (blocked w hw a b hab).elim
      (fun h => vw (av.symm.trans h.symm)) (fun h => uw (bu.symm.trans h.symm))

/-- A genuine failed closing has exactly a singleton available palette,
or exactly two available colours and one rigid unordered edge. -/
theorem failure_cases {R : A → A → Prop} {U : A → Prop}
    (inhabited : ∃ a b, R a b) (available : ∃ c, U c) (no : ¬ Close R U) :
    (∃ u, (∀ c, U c ↔ c = u) ∧ Blocks R u) ∨
    (∃ u v, u ≠ v ∧ (∀ c, U c ↔ c = u ∨ c = v) ∧
      ∀ a b, R a b → (a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
  classical
  obtain ⟨u,hu⟩ := available
  have blocked := (no_close_iff R U).mp no
  by_cases another : ∃ v, U v ∧ v ≠ u
  · obtain ⟨v,hv,vu⟩ := another
    have uv : u ≠ v := fun eq => vu eq.symm
    have edge := (two_blockers_iff R uv).mp ⟨blocked u hu,blocked v hv⟩
    obtain ⟨a,b,hab⟩ := inhabited
    right
    refine ⟨u,v,uv,?_,edge⟩
    intro c
    constructor
    · intro hc
      rcases edge a b hab with ⟨au,bv⟩ | ⟨av,bu⟩
      · simpa only [au,bv] using blocked c hc a b hab
      · exact Or.symm (by simpa only [av,bu] using blocked c hc a b hab)
    · rintro (rfl | rfl)
      · exact hu
      · exact hv
  · left
    refine ⟨u,?_,blocked u hu⟩
    intro c
    constructor
    · intro hc
      by_contra ne
      exact another ⟨c,hc,ne⟩
    · rintro rfl
      exact hu

end SimpleGraph.BinaryConstraints.JointTriangle
