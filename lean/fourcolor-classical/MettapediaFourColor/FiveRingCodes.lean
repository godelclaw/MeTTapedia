import MettapediaFourColor.FiveRingRelay

/-!
# Boolean presentation of the five-ring boundary laws

A positive literal chooses a colour for a slot. Clauses require at
least one colour. Extra choices cannot cure a forbidden simultaneous
choice. Choosing any one colour from each occupied slot therefore
gives a genuine counterexample if the clauses have a model.
-/
namespace FourColor.FiveRingCodes
open FiveCylinder FiveBandPalette FiveRingReturn

abbrev Slot := Fin 3 × Column
abbrev Atom := Slot × Colour
abbrev Clause := List (ℕ × Bool)
abbrev CNF := List Clause
abbrev Field := Slot → Colour

def number (v : Slot) (c : Colour) : ℕ := 1 + (5*v.1.val + v.2.val)*4 + c.val

theorem numbering (v w : Slot) (c d : Colour) :
    1 ≤ number v c ∧ number v c ≤ 60 ∧
    (number v c = number w d ↔ v = w ∧ c = d) := by
  rcases v with ⟨r,i⟩
  rcases w with ⟨s,j⟩
  simp only [number,Prod.mk.injEq,Fin.ext_iff,Colour,Column]
  omega

def models (t : ℕ → Prop) (q : CNF) : Prop :=
  ∀ clause ∈ q, ∃ lit ∈ clause, (t lit.1 ↔ lit.2 = true)

def allOf {α : Type} (xs : List α) (f : α → CNF) : CNF := xs.flatMap f

@[simp] theorem together {t : ℕ → Prop} {p q : CNF} :
    models t (p ++ q) ↔ models t p ∧ models t q := by
  simp [models,or_imp,forall_and]

@[simp] theorem every (t : ℕ → Prop) {n : ℕ} (f : Fin n → CNF) :
    models t (allOf (List.finRange n) f) ↔ ∀ i, models t (f i) := by
  simp only [allOf,models,List.mem_flatMap,List.mem_finRange,true_and]
  exact ⟨fun h i clause hc => h clause ⟨i,hc⟩,fun h clause ⟨i,hc⟩ => h i clause hc⟩

def occupied : CNF := allOf (List.finRange 3) fun r =>
  allOf (List.finRange 5) fun i => [(List.finRange 4).map fun c => (number (r,i) c,true)]

theorem occupied_iff (t : ℕ → Prop) :
    models t occupied ↔ ∀ v, ∃ c, t (number v c) := by
  unfold occupied
  simp only [every]
  simp [models,Prod.forall]

/-- Every clause beyond occupancy forbids one simultaneous pattern. -/
def nogood (ps : List Atom) : CNF := [ps.map fun (v,c) => (number v c,false)]

def rejects (F : Field) (ps : List Atom) : Prop := ∃ p ∈ ps, F p.1 ≠ p.2

def constraints (ps : List (List Atom)) : CNF := occupied ++ allOf ps nogood

theorem exact_encoding (ps : List (List Atom)) :
    (∃ t, models t (constraints ps)) ↔ ∃ F, ∀ p ∈ ps, rejects F p := by
  have split (t : ℕ → Prop) : models t (constraints ps) ↔
      (∀ v, ∃ c, t (number v c)) ∧ ∀ p ∈ ps, ∃ a ∈ p, ¬ t (number a.1 a.2) := by
    rw [constraints,together,occupied_iff]
    apply and_congr_right
    intro _
    constructor
    · intro h p hp
      obtain ⟨lit,hl,eq⟩ := h _ (List.mem_flatMap.mpr ⟨p,hp,List.mem_singleton_self _⟩)
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
      exact ⟨a,ha,fun v => Bool.false_ne_true (eq.mp v)⟩
    · intro h q hq
      obtain ⟨p,hp,hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨a,ha,off⟩ := h p hp
      rw [List.mem_singleton.mp hq]
      exact ⟨_,List.mem_map_of_mem ha,by simp [off]⟩
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨used,ban⟩ := (split t).mp h
    choose F value using used
    refine ⟨F,fun p hp => ?_⟩
    obtain ⟨a,ha,off⟩ := ban p hp
    exact ⟨a,ha,fun e => off (e ▸ value a.1)⟩
  · rintro ⟨F,ok⟩
    let t (i : ℕ) := ∃ v, i = number v (F v)
    refine ⟨t,(split t).mpr ⟨fun v => ⟨_,v,rfl⟩,?_⟩⟩
    intro p hp
    obtain ⟨a,ha,diff⟩ := ok p hp
    refine ⟨a,ha,?_⟩
    rintro ⟨v,e⟩
    obtain ⟨eq,h⟩ := (numbering _ _ _ _).2.2.mp e
    exact diff (by rw [eq,h])

abbrev Bans := List (List Atom)
def legal (F : Field) (q : Bans) : Prop := ∀ p ∈ q, rejects F p
def each {n : ℕ} (f : Fin n → Bans) : Bans := (List.finRange n).flatMap f
def edge (v w : Slot) : Bans := each fun c : Colour => [[(v,c),(w,c)]]
def ring (r : Fin 3) : Bans := each fun i : Column => edge (r,i) (r,i+1)
def omitD (r : Fin 3) : Bans := each fun i : Column => [[((r,i),3)]]
def band (r s : Fin 3) : Bans :=
  ring r ++ ring s ++ each fun i : Column => edge (s,i) (r,i) ++ edge (s,i) (r,i+1)
def rare (r : Fin 3) : Bans := each fun i : Column => each fun j : Column =>
  if i = j then [] else [[((r,i),3),((r,j),3)]]
def atRow (F : Field) (r : Fin 3) : Word := fun i => F (r,i)

variable (F : Field)
@[simp] theorem both (p q : Bans) : legal F (p ++ q) ↔ legal F p ∧ legal F q := by
  simp [legal,or_imp,forall_and]

@[simp] theorem allIndices {n : ℕ} (f : Fin n → Bans) :
    legal F (each f) ↔ ∀ i, legal F (f i) := by
  simp only [legal,each,List.mem_flatMap,List.mem_finRange,true_and]
  exact ⟨fun h i p hp => h p ⟨i,hp⟩,fun h p ⟨i,hp⟩ => h i p hp⟩

@[simp] theorem single (p : List Atom) : legal F [p] ↔ rejects F p := by
  simp [legal]

@[simp] theorem reject_cons (v : Slot) (c : Colour) (ps : List Atom) :
    rejects F ((v,c)::ps) ↔ F v ≠ c ∨ rejects F ps := by
  unfold rejects
  constructor
  · rintro ⟨a,h,ne⟩
    rcases List.mem_cons.mp h with e|tail
    · subst a; exact Or.inl ne
    · exact Or.inr ⟨a,tail,ne⟩
  · rintro (ne|⟨a,h,ne⟩)
    · exact ⟨(v,c),List.mem_cons_self,ne⟩
    · exact ⟨a,List.mem_cons_of_mem _ h,ne⟩

@[simp] theorem reject_nil : ¬ rejects F [] := by simp [rejects]

@[simp] theorem diff (v w : Slot) : legal F (edge v w) ↔ F v ≠ F w := by
  rw [edge,allIndices]
  simp only [single,reject_cons,reject_nil,or_false]
  constructor
  · intro h eq
    simpa [eq] using h (F w)
  · intro ne c
    by_cases h : F v = c
    · exact Or.inr fun e => ne (h.trans e.symm)
    · exact Or.inl h

@[simp] theorem around (r : Fin 3) : legal F (ring r) ↔ rim (atRow F r) := by
  simp [ring,rim,atRow]

@[simp] theorem missing (r : Fin 3) : legal F (omitD r) ↔ cap 3 (atRow F r) := by
  rw [omitD,allIndices]
  simp [legal,rejects,cap,atRow,ne_comm]

@[simp] theorem adjacent (r s : Fin 3) :
    legal F (band r s) ↔ joins (atRow F r) (atRow F s) := by
  simp only [band,both,around,allIndices,diff,joins,atRow,and_assoc]

@[simp] theorem once (r : Fin 3) : legal F (rare r) ↔ Sparse 3 (atRow F r) := by
  simp only [rare,allIndices,Sparse,atRow]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  by_cases same : i = j
  · simp [same,legal]
  · simp [same]
    tauto

end FourColor.FiveRingCodes
