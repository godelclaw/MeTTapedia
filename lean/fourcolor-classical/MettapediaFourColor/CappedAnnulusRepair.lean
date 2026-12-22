import MettapediaFourColor.CappedAnnulusMap
import FourColor.Color

/-!
# Compatible whole-colouring reconstruction across interchangeable caps

The cap proof consumes the restriction of one complete smaller colouring.
Every actual annular attachment lies outside the recoloured active core.
The supplied local repair therefore reconstructs the complete larger graph
without changing that exterior field. Two different cap implementations
compose through the same complete intermediate colouring.
-/

namespace FourColor.CappedAnnulus

open SimpleGraph
set_option backward.isDefEq.respectTransparency false

variable {A B C D : CapData}

def leftCapEmbedding (left right : CapData) (n : ℕ) : left.graph ↪g graph left right n where
  toFun v := .inl (.inl v)
  inj' := fun _ _ same => Sum.inl.inj (Sum.inl.inj same)
  map_rel_iff' := Iff.rfl

def rightCapEmbedding (left right : CapData) (n : ℕ) : right.graph ↪g graph left right n where
  toFun v := .inl (.inr v)
  inj' := fun _ _ same => Sum.inr.inj (Sum.inl.inj same)
  map_rel_iff' := Iff.rfl

def Repairs (M : CapMap A B) (active : Set (Cap A)) : Prop :=
  ∀ side, ∀ field : B.graph.Coloring Color, ∃ full : A.graph.Coloring Color,
    ∀ v, v ∉ active → full v = field (M.value side v)

def leftActive (active : Set (Cap A)) (right : CapData) (n : ℕ) : Set (Vertex A right n) :=
  {x | match x with
    | .inl (.inl v) => v ∈ active
    | _ => False}

def rightActive (active : Set (Cap A)) (left : CapData) (n : ℕ) : Set (Vertex left A n) :=
  {x | match x with
    | .inl (.inr v) => v ∈ active
    | _ => False}

@[simp] theorem mem_leftActive (active : Set (Cap A)) (right : CapData) (n : ℕ) (v : Cap A) :
    Sum.inl (Sum.inl v) ∈ leftActive active right n ↔ v ∈ active := Iff.rfl
@[simp] theorem leftActive_other (active : Set (Cap A)) (right : CapData) (n : ℕ)
    (v : Cap right) : Sum.inl (Sum.inr v) ∉ leftActive active right n := id
@[simp] theorem leftActive_row (active : Set (Cap A)) (right : CapData) (n : ℕ)
    (row : Row n × Column) : Sum.inr row ∉ leftActive active right n := id
@[simp] theorem mem_rightActive (active : Set (Cap A)) (left : CapData) (n : ℕ) (v : Cap A) :
    Sum.inl (Sum.inr v) ∈ rightActive active left n ↔ v ∈ active := Iff.rfl
@[simp] theorem rightActive_other (active : Set (Cap A)) (left : CapData) (n : ℕ)
    (v : Cap left) : Sum.inl (Sum.inl v) ∉ rightActive active left n := id
@[simp] theorem rightActive_row (active : Set (Cap A)) (left : CapData) (n : ℕ)
    (row : Row n × Column) : Sum.inr row ∉ rightActive active left n := id

theorem reconstruct_left (M : CapMap A B) (active : Set (Cap A))
    (unattached : ∀ v c, attach A false v c → v ∉ active) (repair : Repairs M active)
    (right : CapData) (n : ℕ) (field : (graph B right n).Coloring Color) :
    ∃ full : (graph A right n).Coloring Color,
      ∀ v, v ∉ leftActive active right n → full v = field (leftProject M right n v) := by
  let capField := field.comp (leftCapEmbedding B right n).toHom
  obtain ⟨capFull,fixed⟩ := repair false capField
  let value : Vertex A right n → Color
    | .inl (.inl v) => capFull v
    | .inl (.inr v) => field (.inl (.inr v))
    | .inr row => field (.inr row)
  have valid : ∀ u v, (graph A right n).Adj u v → value u ≠ value v := by
    rintro ((u | u) | ⟨i,c⟩) ((v | v) | ⟨j,d⟩) edge
    · exact capFull.valid edge
    · exact edge.elim
    · change capFull u ≠ field (.inr (j,d))
      rw [fixed u (unattached u d edge.2)]
      exact field.valid (show (graph B right n).Adj (.inl (.inl (M.value false u)))
        (.inr (j,d)) from ⟨edge.1,M.attach_sound false u d edge.2⟩)
    · exact edge.elim
    · exact field.valid edge
    · exact field.valid edge
    · change field (.inr (i,c)) ≠ capFull v
      rw [fixed v (unattached v c edge.2)]
      exact field.valid (show (graph B right n).Adj (.inr (i,c))
        (.inl (.inl (M.value false v))) from ⟨edge.1,M.attach_sound false v c edge.2⟩)
    · exact field.valid edge
    · exact field.valid edge
  refine ⟨.mk value (fun edge => valid _ _ edge),?_⟩
  rintro ((v | v) | row) outside
  · exact fixed v outside
  · rfl
  · rfl

theorem reconstruct_right (M : CapMap A B) (active : Set (Cap A))
    (unattached : ∀ v c, attach A true v c → v ∉ active) (repair : Repairs M active)
    (left : CapData) (n : ℕ) (field : (graph left B n).Coloring Color) :
    ∃ full : (graph left A n).Coloring Color,
      ∀ v, v ∉ rightActive active left n → full v = field (rightProject M left n v) := by
  let capField := field.comp (rightCapEmbedding left B n).toHom
  obtain ⟨capFull,fixed⟩ := repair true capField
  let value : Vertex left A n → Color
    | .inl (.inl v) => field (.inl (.inl v))
    | .inl (.inr v) => capFull v
    | .inr row => field (.inr row)
  have valid : ∀ u v, (graph left A n).Adj u v → value u ≠ value v := by
    rintro ((u | u) | ⟨i,c⟩) ((v | v) | ⟨j,d⟩) edge
    · exact field.valid edge
    · exact edge.elim
    · exact field.valid edge
    · exact edge.elim
    · exact capFull.valid edge
    · change capFull u ≠ field (.inr (j,d))
      rw [fixed u (unattached u d edge.2)]
      exact field.valid (show (graph left B n).Adj (.inl (.inr (M.value true u)))
        (.inr (j,d)) from ⟨edge.1,M.attach_sound true u d edge.2⟩)
    · exact field.valid edge
    · change field (.inr (i,c)) ≠ capFull v
      rw [fixed v (unattached v c edge.2)]
      exact field.valid (show (graph left B n).Adj (.inr (i,c))
        (.inl (.inr (M.value true v))) from ⟨edge.1,M.attach_sound true v c edge.2⟩)
    · exact field.valid edge
  refine ⟨.mk value (fun edge => valid _ _ edge),?_⟩
  rintro ((v | v) | row) outside
  · rfl
  · exact fixed v outside
  · rfl

/-- Heterogeneous cap repairs retain the same whole annular field.
Neither repair selects independent boundary colours. -/
theorem reconstruct_joint (M : CapMap A B) (N : CapMap C D)
    (activeA : Set (Cap A)) (activeC : Set (Cap C))
    (unattachedA : ∀ v c, attach A false v c → v ∉ activeA)
    (unattachedC : ∀ v c, attach C true v c → v ∉ activeC)
    (repairA : Repairs M activeA) (repairC : Repairs N activeC)
    (n : ℕ) (field : (graph B D n).Coloring Color) :
    ∃ middle : (graph B C n).Coloring Color,
    ∃ full : (graph A C n).Coloring Color,
      (∀ v, v ∉ rightActive activeC B n → middle v = field (rightProject N B n v)) ∧
      (∀ v, v ∉ leftActive activeA C n → full v = middle (leftProject M C n v)) ∧
      ∀ row : Row n × Column, full (.inr row) = field (.inr row) := by
  obtain ⟨middle,second⟩ := reconstruct_right N activeC unattachedC repairC B n field
  obtain ⟨full,first⟩ := reconstruct_left M activeA unattachedA repairA C n middle
  refine ⟨middle,full,second,first,?_⟩
  intro row
  exact (first (.inr row) (by change ¬ False; trivial)).trans
    (second (.inr row) (by change ¬ False; trivial))

end FourColor.CappedAnnulus
