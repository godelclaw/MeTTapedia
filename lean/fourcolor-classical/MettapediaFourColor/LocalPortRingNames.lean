import MettapediaFourColor.LocalPortRingRigid

/-!
# One bit for hubs and one bit for the common lists

Reserve zero. Use the first bit of each quotient colour for the
hub name, excluding it from the two remaining choices of a petal.
When two such lists agree, the second bits distinguish the ends
of every edge that survived the contraction.
-/
namespace FourColor.Augment.Local.Port.Ring
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
local instance (V : Type) : DecidableEq V := Classical.typeDecidableEq V

variable {V : Type} {G : SimpleGraph V} {S T : Finset V} {L : V → Finset Ink} {x y : V}

def hub (c : Ink) : Ink := if c.1 = 0 then red else blue

def other (c : Ink) : Ink :=
  if c.2 = 0 then purple else if c.1 = 0 then blue else red

def options (c : Ink) : Finset Ink :=
  if c.1 = 0 then {purple,blue} else {purple,red}

theorem palette :
    (∀ a : Ink, hub a ≠ 0 ∧ (options a).card = 2 ∧ other a ∈ options a ∧
      ∀ b ∈ options a, b ≠ 0 ∧ b ≠ hub a) ∧
    ∀ a b : Ink, a ≠ b → options a = options b → other a ≠ other b := by
  decide +kernel

/-- S consists of the vertices to be restored from lists.
All vertices outside S and H receive the reserved name. -/
structure Frame (G : SimpleGraph V) (S : Finset V) (H : V → Prop) : Prop where
  separate : ∀ ⦃v⦄, H v → v ∉ S
  hubs : ∀ ⦃v w⦄, H v → H w → ¬G.Adj v w
  reserved : ∀ ⦃v w⦄, v ∉ S → ¬H v → w ∉ S → ¬H w → ¬G.Adj v w
  thin : Thin G S

variable {H : V → Prop} {p : V → Ink}

def assemble (S : Finset V) (H : V → Prop) (p q : V → Ink) (v : V) : Ink :=
  if v ∈ S then q v else if H v then hub (p v) else 0

theorem assemble_ok (f : Frame G S H)
    (same : ∀ ⦃v w⦄, v ∈ S → H w → G.Adj v w → p v = p w)
    {q : V → Ink} (ok : ∀ v ∈ S, q v ∈ options (p v))
    (edges : ∀ ⦃v w⦄, v ∈ S → w ∈ S → G.Adj v w → q v ≠ q w) :
    Vertex.Proper G (assemble S H p q) := by
  have inside {v w} (mv : v ∈ S) (e : G.Adj v w) : q v ≠ assemble S H p q w := by
    obtain ⟨nz,away⟩ := (palette.1 (p v)).2.2.2 _ (ok v mv)
    unfold assemble
    split_ifs with m h
    · exact edges mv m e
    · rw [← same mv h e]
      exact away
    exact nz
  intro v w e
  by_cases a : v ∈ S
  · rw [assemble,ite_eq_left a]
    exact inside a e
  by_cases b : w ∈ S
  · change assemble S H p q v ≠ (if w ∈ S then q w else if H w then hub (p w) else 0)
    rw [ite_eq_left b]
    exact (inside b e.symm).symm
  simp only [assemble,ite_eq_right a,ite_eq_right b]
  split_ifs with hv hw hw
  · exact False.elim (f.hubs hv hw e)
  · exact (palette.1 _).1
  · exact (palette.1 _).1.symm
  exact False.elim (f.reserved a hv b hw e)

theorem restore (f : Frame G S H)
    (same : ∀ ⦃v w⦄, v ∈ S → H w → G.Adj v w → p v = p w)
    (diff : ∀ ⦃v w⦄, v ∈ S → w ∈ S → G.Adj v w → p v ≠ p w) :
    ∃ r, Vertex.Proper G r ∧ (∀ v, H v → r v = hub (p v)) ∧
      ∀ v, v ∉ S → ¬H v → r v = 0 := by
  have plenty : Plenty (fun v => options (p v)) S := fun v _ => (palette.1 (p v)).2.1.ge
  obtain ⟨q,mem,step⟩ := fill f.thin plenty (other ∘ p)
    (fun v _ => (palette.1 (p v)).2.2.1)
    (fun _ _ m n e => palette.2 _ _ (diff m n e))
  refine ⟨_,assemble_ok f same mem step,?_,?_⟩
  · intro v h
    rw [assemble,ite_eq_right (f.separate h),ite_eq_left h]
  intro v m h
  rw [assemble,ite_eq_right m,ite_eq_right h]

end
end FourColor.Augment.Local.Port.Ring
