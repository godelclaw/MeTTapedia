import MettapediaFourColor.CoherentThetaChoice
import MettapediaFourColor.ChordedThetaListRepair

/-!
# A theta with a jointly selected spoke and a two-port anchor

The upper path has five internal vertices, including an anchor which
avoids two adjacent exterior colours and a vertex coupled to one spoke.
The lower path has arbitrary length. Seven observed exterior colours and
their actual inequalities supply all choices in one complete colouring.
The exact path relations are used throughout, rather than endpoint marginals.
-/
namespace FourColor.CoherentThetaListRepair
open SimpleGraph ThreeColourPathRelation

abbrev Vertex (q : ℕ) := Option (ThetaWheelListRepair.Vertex 4 q)

def upper {q : ℕ} (i : Fin 5) : Vertex q := some (.inr (.inl i))
def lower {q : ℕ} (i : Fin (q + 1)) : Vertex q := some (.inr (.inr i))

def graph (q : ℕ) : SimpleGraph (Vertex q) where
  Adj
    | some u, some v => (ThetaWheelListRepair.graph 4 q).Adj u v
    | some u, none | none, some u => u = .inr (.inl 2)
    | none, none => False
  symm := ⟨by
    rintro (_ | u) (_ | v) edge
    · exact edge
    · exact edge
    · exact edge
    · exact (ThetaWheelListRepair.graph _ _).adj_symm edge⟩
  loopless := ⟨by
    rintro (_ | u) edge
    · exact edge
    · exact (ThetaWheelListRepair.graph _ _).loopless.irrefl _ edge⟩

instance (q : ℕ) : DecidableRel (graph q).Adj := by
  rintro (u | _) (v | _) <;> dsimp only [graph] <;> infer_instance

def Edges {T : Type*} {q : ℕ} (outside : Fin 7 → T) (bottom : Fin (q + 1) → T) : Prop :=
  outside 0 ≠ outside 1 ∧ outside 2 ≠ outside 1 ∧ outside 3 ≠ outside 5 ∧
    outside 5 ≠ outside 6 ∧ outside 5 ≠ outside 4 ∧ outside 6 ≠ outside 4 ∧
      bottom (Fin.last q) ≠ outside 6

def Fits {T : Type*} {q : ℕ} (outside : Fin 7 → T) (bottom : Fin (q + 1) → T)
    (field : Vertex q → T) : Prop :=
  field (upper 0) ≠ outside 0 ∧ field (upper 1) ≠ outside 0 ∧
    field (upper 1) ≠ outside 1 ∧ field (upper 3) ≠ outside 4 ∧
      field (upper 4) ≠ outside 4 ∧ field none ≠ outside 2 ∧
        field none ≠ outside 3 ∧ ∀ i, field (lower i) ≠ bottom i

theorem fits_map {T U : Type*} {q : ℕ} (f : T → U) (injective : Function.Injective f)
    (outside : Fin 7 → T) (bottom : Fin (q + 1) → T) (field : Vertex q → T)
    (fit : Fits outside bottom field) : Fits (f ∘ outside) (f ∘ bottom) (f ∘ field) := by
  rcases fit with ⟨h0, h1, hx, h3, h4, hp, hq, low⟩
  exact ⟨injective.ne h0, injective.ne h1, injective.ne hx, injective.ne h3,
    injective.ne h4, injective.ne hp, injective.ne hq, fun i => injective.ne (low i)⟩

private theorem five_edges : ∀ a b c d e : Palette,
    a ≠ b → b ≠ c → c ≠ d → d ≠ e → ∀ i j : Fin 5,
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
        ![a,b,c,d,e] i ≠ ![a,b,c,d,e] j := by decide +kernel

private theorem available : ∀ b x : Palette, ∃ s : Palette, s ≠ b ∧ s ≠ x :=
  by decide +kernel

theorem palette_repair {q : ℕ} (outside : Fin 7 → Palette)
    (bottom : Fin (q + 1) → Palette) (edges : Edges outside bottom) :
    ∃ C : (graph q).Coloring Palette, Fits outside bottom C := by
  obtain ⟨s, sb, sx⟩ := available (outside 0) (outside 1)
  obtain ⟨z,a,b,zp,zq,ab,first,second,thirdPath⟩ := CoherentThetaChoice.supplied
    [outside 4] (List.ofFn bottom) (outside 0) (outside 1) s
    (outside 2) (outside 3) (outside 4) (outside 5) (outside 6) (bottom (Fin.last q))
    edges.1 sb sx edges.2.1 edges.2.2.1 edges.2.2.2.1 edges.2.2.2.2.1
    edges.2.2.2.2.2.1 edges.2.2.2.2.2.2 (by simp) (List.mem_ofFn.mpr ⟨_,rfl⟩)
  obtain ⟨t,ta,tb,ts⟩ := first
  let blocked : Fin 3 → Palette := ![z, outside 4, outside 4]
  have right : Feasible (List.ofFn blocked) s b := by
    simpa [blocked, List.ofFn_succ, PairedColourPath.word] using second
  obtain ⟨path, path_first, path_avoid, path_last, path_edges⟩ := realize blocked s b right
  obtain ⟨down, down_first, down_avoid, down_last, down_edges⟩ := realize bottom a b thirdPath
  let up : Fin 5 → Palette := ![t,s,path 1,path 2,path 3]
  have up_edges : ∀ i j : Fin 5,
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) → up i ≠ up j := by
    apply five_edges t s (path 1) (path 2) (path 3) ts
    · have step := path_edges 0 1 (Or.inl rfl)
      simpa only [path_first] using step
    · exact path_edges 1 2 (Or.inl rfl)
    · exact path_edges 2 3 (Or.inl rfl)
  let value : ThetaWheelListRepair.Vertex 4 q → Palette
    | .inl false => a
    | .inl true => b
    | .inr (.inl i) => up i
    | .inr (.inr i) => down i.succ
  have down_left : down (0 : Fin (q + 1)).succ ≠ a := by
    have step := down_edges (0 : Fin (q + 2)) (0 : Fin (q + 1)).succ (Or.inl rfl)
    simpa only [down_first] using step.symm
  let core : (ThetaWheelListRepair.graph 4 q).Coloring Palette := .mk value (by
    rintro (u | (i | i)) (v | (j | j)) edge
    · cases u <;> cases v
      · exact (edge rfl).elim
      · exact ab
      · exact ab.symm
      · exact (edge rfl).elim
    · cases u
      · change j = 0 at edge
        simpa only [value,edge,up,Matrix.cons_val_zero] using ta.symm
      · change j = Fin.last 4 at edge
        simpa [value,edge,up] using path_last.symm
    · cases u
      · change j = 0 at edge
        simpa only [value,edge] using down_left.symm
      · change j = Fin.last q at edge
        simpa [value,edge] using down_last.symm
    · cases v
      · change i = 0 at edge
        simpa only [value,edge,up,Matrix.cons_val_zero] using ta
      · change i = Fin.last 4 at edge
        simpa [value,edge,up] using path_last
    · exact up_edges i j edge
    · exact edge.elim
    · cases v
      · change i = 0 at edge
        simpa only [value,edge] using down_left
      · change i = Fin.last q at edge
        simpa [value,edge] using down_last
    · exact edge.elim
    · exact down_edges i.succ j.succ (by
        change i.val + 1 = j.val ∨ j.val + 1 = i.val at edge
        simp only [Fin.val_succ]
        omega))
  have root_spoke : core (.inr (.inl 2)) ≠ z := by
    change path 1 ≠ z
    simpa [blocked] using path_avoid 0
  let field : Vertex q → Palette
    | none => z
    | some i => core i
  let C : (graph q).Coloring Palette := .mk field (by
    rintro (_ | u) (_ | v) edge
    · exact edge.elim
    · change v = .inr (.inl 2) at edge
      subst v
      exact root_spoke.symm
    · change u = .inr (.inl 2) at edge
      subst u
      exact root_spoke
    · exact core.valid edge)
  refine ⟨C,tb,sb,sx,?_,?_,zp,zq,?_⟩
  · change path 2 ≠ outside 4
    simpa [blocked] using path_avoid 1
  · change path 3 ≠ outside 4
    simpa [blocked] using path_avoid 2
  · intro i
    exact down_avoid i

theorem repair {q : ℕ} (hub : Color) (outside : Fin 7 → Color)
    (bottom : Fin (q + 1) → Color) (edges : Edges outside bottom)
    (outside_ne : ∀ i, outside i ≠ hub) (bottom_ne : ∀ i, bottom i ≠ hub) :
    ∃ C : (graph q).Coloring Color, (∀ v, C v ≠ hub) ∧ Fits outside bottom C := by
  let index := ChordedThetaListRepair.colourIndex hub
  let lift := ChordedThetaListRepair.paletteColour hub
  have lift_index (c : Color) (different : c ≠ hub) : lift (index c) = c :=
    ChordedThetaListRepair.palette_index hub c different
  have index_ne {a b : Color} (ha : a ≠ hub) (hb : b ≠ hub) (apart : a ≠ b) :
      index a ≠ index b := fun same => apart
        ((lift_index a ha).symm.trans ((congrArg lift same).trans (lift_index b hb)))
  have mapped : Edges (index ∘ outside) (index ∘ bottom) :=
    ⟨index_ne (outside_ne 0) (outside_ne 1) edges.1,
      index_ne (outside_ne 2) (outside_ne 1) edges.2.1,
      index_ne (outside_ne 3) (outside_ne 5) edges.2.2.1,
      index_ne (outside_ne 5) (outside_ne 6) edges.2.2.2.1,
      index_ne (outside_ne 5) (outside_ne 4) edges.2.2.2.2.1,
      index_ne (outside_ne 6) (outside_ne 4) edges.2.2.2.2.2.1,
      index_ne (bottom_ne _) (outside_ne 6) edges.2.2.2.2.2.2⟩
  obtain ⟨field, fit⟩ := palette_repair (index ∘ outside) (index ∘ bottom) mapped
  let C : (graph q).Coloring Color := .mk (lift ∘ field) (by
    intro u v edge same
    exact field.valid edge (ChordedThetaListRepair.palette_injective hub same))
  have first : lift ∘ (index ∘ outside) = outside := funext (fun i => lift_index _ (outside_ne i))
  have last : lift ∘ (index ∘ bottom) = bottom := funext (fun i => lift_index _ (bottom_ne i))
  have transported := fits_map lift (ChordedThetaListRepair.palette_injective hub)
    (index ∘ outside) (index ∘ bottom) field fit
  refine ⟨C, fun _ => ChordedThetaListRepair.palette_avoids hub _, ?_⟩
  change Fits outside bottom (lift ∘ field)
  simpa only [first,last] using transported

end FourColor.CoherentThetaListRepair
