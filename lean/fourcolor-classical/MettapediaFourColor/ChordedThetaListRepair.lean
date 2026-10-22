import MettapediaFourColor.ThreeColourPathRelation
import MettapediaFourColor.ThetaWheelListRepair

/-!
# Joint reconstruction of a theta with a chord beside a junction

The added edge joins the second junction to the first vertex of the
lower path. Both junctions have three available colours; every internal
path vertex omits one of these three. Exact joint path relations close
the triangle and both paths, for arbitrary path lengths and omitted colours.
The same whole exterior field supplies all omitted colours in applications.
-/

namespace FourColor.ChordedThetaListRepair

open SimpleGraph ThreeColourPathRelation

abbrev Vertex := ThetaWheelListRepair.Vertex

def chord {p q : ℕ} (u v : Vertex p q) : Prop :=
  (u = .inl true ∧ v = .inr (.inr 0)) ∨ (v = .inl true ∧ u = .inr (.inr 0))

def graph (p q : ℕ) : SimpleGraph (Vertex p q) where
  Adj u v := (ThetaWheelListRepair.graph p q).Adj u v ∨ chord u v
  symm := ⟨by
    intro u v edge
    rcases edge with edge | edge
    · exact Or.inl edge.symm
    · exact Or.inr edge.symm⟩
  loopless := ⟨by
    intro v edge
    rcases edge with edge | edge
    · exact (ThetaWheelListRepair.graph p q).irrefl edge
    · rcases edge with ⟨rfl,same⟩ | ⟨rfl,same⟩ <;> cases same⟩

instance (p q : ℕ) : DecidableRel (graph p q).Adj := by
  intro u v
  unfold graph chord
  infer_instance

theorem palette_repair {p q : ℕ}
    (upper : Fin (p + 1) → Palette) (lower : Fin (q + 1) → Palette) :
    ∃ C : (graph p q).Coloring Palette,
      (∀ i, C (.inr (.inl i)) ≠ upper i) ∧
      (∀ i, C (.inr (.inr i)) ≠ lower i) := by
  have up_cons : List.ofFn upper = upper 0 :: List.ofFn (fun i : Fin p => upper i.succ) :=
    List.ofFn_succ
  obtain ⟨a,b,c,hab,hac,hbc,hc,up_possible,down_possible⟩ :=
    triangle_paths (upper 0) (List.ofFn (fun i : Fin p => upper i.succ))
      (List.ofFn (fun i : Fin q => lower i.succ)) (lower 0)
  rw [← up_cons] at up_possible
  obtain ⟨up,up_first,up_avoid,up_last,up_edges⟩ := realize upper a b up_possible
  obtain ⟨down,down_first,down_avoid,down_last,down_edges⟩ :=
    realize (fun i : Fin q => lower i.succ) c b down_possible
  let value : Vertex p q → Palette
    | .inl false => a
    | .inl true => b
    | .inr (.inl i) => up i.succ
    | .inr (.inr i) => down i
  have up_left : up (0 : Fin (p + 1)).succ ≠ a := by
    have h := up_edges (0 : Fin (p + 2)) (0 : Fin (p + 1)).succ (Or.inl rfl)
    simpa only [up_first] using h.symm
  have up_right : up (Fin.last p).succ ≠ b := up_last
  have valid : ∀ u v, (graph p q).Adj u v → value u ≠ value v := by
    intro u v edge
    rcases edge with edge | edge
    · rcases u with u | (i | i) <;> rcases v with v | (j | j)
      · cases u <;> cases v
        · exact (edge rfl).elim
        · exact hab
        · exact hab.symm
        · exact (edge rfl).elim
      · cases u
        · change j = 0 at edge
          simpa only [value,edge] using up_left.symm
        · change j = Fin.last p at edge
          simpa only [value,edge] using up_right.symm
      · cases u
        · change j = 0 at edge
          simpa only [value,edge,down_first] using hac
        · change j = Fin.last q at edge
          simpa only [value,edge] using down_last.symm
      · cases v
        · change i = 0 at edge
          simpa only [value,edge] using up_left
        · change i = Fin.last p at edge
          simpa only [value,edge] using up_right
      · exact up_edges i.succ j.succ (by
          change i.val + 1 = j.val ∨ j.val + 1 = i.val at edge
          simp only [Fin.val_succ]
          omega)
      · exact edge.elim
      · cases v
        · change i = 0 at edge
          simpa only [value,edge,down_first] using hac.symm
        · change i = Fin.last q at edge
          simpa only [value,edge] using down_last
      · exact edge.elim
      · exact down_edges i j edge
    · rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simpa only [value,down_first] using hbc
      · simpa only [value,down_first] using hbc.symm
  refine ⟨.mk value (fun edge => valid _ _ edge),up_avoid,?_⟩
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change down 0 ≠ lower 0
    rw [down_first]
    exact hc
  · exact down_avoid j

def paletteColour (a : Color) (i : Palette) : Color := ![Color.c1,Color.c2,Color.c3] i + a

def colourIndex (a c : Color) : Palette :=
  if c + a = Color.c1 then 0 else if c + a = Color.c2 then 1 else 2

theorem palette_injective : ∀ a : Color, Function.Injective (paletteColour a) := by
  decide +kernel

theorem palette_avoids : ∀ a : Color, ∀ i : Palette, paletteColour a i ≠ a := by
  decide +kernel

theorem palette_index : ∀ a c : Color, c ≠ a → paletteColour a (colourIndex a c) = c := by
  decide +kernel

/-- The two junctions and both complete paths are reconstructed together.
No parity, bounded length or independent endpoint choices are assumed. -/
theorem repair {p q : ℕ} (a : Color)
    (upper : Fin (p + 1) → Color) (lower : Fin (q + 1) → Color)
    (upper_ne : ∀ i, upper i ≠ a) (lower_ne : ∀ i, lower i ≠ a) :
    ∃ C : (graph p q).Coloring Color,
      (∀ v, C v ≠ a) ∧
      (∀ i, C (.inr (.inl i)) ≠ upper i) ∧
      (∀ i, C (.inr (.inr i)) ≠ lower i) := by
  obtain ⟨field,up,down⟩ := palette_repair (fun i => colourIndex a (upper i))
    (fun i => colourIndex a (lower i))
  let C : (graph p q).Coloring Color := .mk (fun v => paletteColour a (field v))
    (fun edge => fun same => field.valid edge (palette_injective a same))
  refine ⟨C,fun v => palette_avoids _ _,?_,?_⟩
  · intro i same
    apply up i
    apply palette_injective a
    rw [palette_index a _ (upper_ne i)]
    exact same
  · intro i same
    apply down i
    apply palette_injective a
    rw [palette_index a _ (lower_ne i)]
    exact same

end FourColor.ChordedThetaListRepair
