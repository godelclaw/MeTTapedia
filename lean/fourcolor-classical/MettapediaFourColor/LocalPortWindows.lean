import MettapediaFourColor.LocalPortRefill

/-!
# Independent choices with one common colouring

Keep an indexed collection of virtual pentagons. Each must
protect all five readings of every other one. They may share
endpoints. A step takes place on the full graph and preserves
the readings of all the remaining windows. No disjointness of
interior components is assumed.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Ten
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {a : Ink}
  {k : ℕ} [NeZero k] {z : Fin k → W} {s : Ten.Site → Fin k}
  {i j l : Ten.Site} {w v : Word 5} {t : Ten.Phase} {e : Ten.Palette}

namespace PlanarCuts
open Pentagon
variable {J : Type} {S : J → Ten.Site → Fin k}

structure Windows (H : SimpleGraph W) (p : W → Ink) (z : Fin k → W)
    (S : J → Ten.Site → Fin k) : Prop where
  disk : ∀ i, Pentagon H p z (S i)
  separate : ∀ i j, i ≠ j → ∀ u, protectedSite (S i) (S j u)

namespace Windows

def Frame (p : W → Ink) (z : Fin k → W) (S : J → Ten.Site → Fin k)
    (E : J → Ten.Palette) :=
  ∀ i, E i 0 = p (z (S i 0)) ∧ E i 1 = p (z (S i 4))

def Fixed (z : Fin k → W) (S : J → Ten.Site → Fin k) (p q : W → Ink) :=
  ∀ x, (∀ i, protectedSite (S i) x) → q (z x) = p (z x)

omit [NeZero k] in
theorem Fixed.trans {r : W → Ink} (h : Fixed z S p q) (e : Fixed z S q r) : Fixed z S p r :=
  fun x f => (e x f).trans (h x f)

variable (b : Windows H p z S)
include b

theorem frame (path : Vertex.Route H p q) : ∃ E, Frame q z S E := by
  choose E h using fun i => Ten.names _ _ ((b.disk i).side 4 q path).symm
  exact ⟨E,h⟩

theorem change_one (path : Vertex.Route H p q) (i : J)
    (ok : valid v) (a : v 0 = q (z (S i 0))) (c : v 4 = q (z (S i 4))) :
    ∃ r, Vertex.Route H q r ∧ r ∘ z ∘ S i = v ∧ Fixed z S q r ∧
      ∀ j, i ≠ j → r ∘ z ∘ S j = q ∘ z ∘ S j := by
  obtain ⟨r,h,e,f⟩ := (b.disk i).refill path ok a c
  exact ⟨r,h,e,fun x g => f x (g i),fun j ne => funext fun u => f _ (b.separate i j ne u)⟩

theorem endpoint (i : J) (u : Ten.Site) (endpt : u = 0 ∨ u = 4) :
    ∀ j, protectedSite (S j) (S i u) := by
  intro j
  by_cases eq : j = i
  · subst j
    rcases endpt with rfl|rfl
    · exact .inl rfl
    exact .inr (.inl rfl)
  exact b.separate j i eq u

theorem program (path : Vertex.Route H p q) (V : J → Word 5)
    (validity : ∀ i, valid (V i))
    (endpoints : ∀ i, V i 0 = q (z (S i 0)) ∧ V i 4 = q (z (S i 4))) (T : Finset J) :
    ∃ r, Vertex.Route H q r ∧ Fixed z S q r ∧ ∀ i ∈ T, r ∘ z ∘ S i = V i := by
  induction T using Finset.induction_on with
  | empty => exact ⟨q,.refl,fun _ _ => rfl,by simp⟩
  | @insert i T ne ih =>
    obtain ⟨r,h,f,t⟩ := ih
    obtain ⟨o,j,v,g,untouched⟩ := b.change_one (path.trans h) i (validity i)
      ((endpoints i).1.trans (f _ (b.endpoint i 0 (.inl rfl))).symm)
      ((endpoints i).2.trans (f _ (b.endpoint i 4 (.inr rfl))).symm)
    refine ⟨o,h.trans j,f.trans g,?_⟩
    intro l mem
    rcases Finset.mem_insert.mp mem with rfl|u
    · exact v
    exact (untouched l (by rintro rfl; exact ne u)).trans (t l u)

theorem realize [Finite J] (path : Vertex.Route H p q)
    {E : J → Ten.Palette} (names : Frame q z S E) (u : J → Ten.Phase) :
    ∃ r, Vertex.Route H q r ∧ Fixed z S q r ∧ ∀ i, r ∘ z ∘ S i = Ten.paint (E i) (u i) := by
  let _ := Fintype.ofFinite J
  obtain ⟨r,h,f,g⟩ := b.program path (fun i => Ten.paint (E i) (u i))
    (fun i => (Ten.filling _ _).1) (fun i =>
      ⟨(Ten.filling _ _).2.1.trans (names i).1,(Ten.filling _ _).2.2.trans (names i).2⟩)
    Finset.univ
  exact ⟨r,h,f,fun i => g i (Finset.mem_univ _)⟩

end Windows
end PlanarCuts


end
end FourColor.Augment.Local.Port.Dual
