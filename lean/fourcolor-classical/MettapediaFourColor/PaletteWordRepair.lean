import MettapediaFourColor.PaletteBoundaryInterpolation

/-!
# Three short palette words reconstruct one joint field

Each source palette is moved to a common centre by at most three exchanges
with the spare colour. Integer layers retain the exact word prefix at each
vertex. Distinct active layers have no common vertex or connecting edge.
The resulting common field is proper on every original edge.

The source three-colouring and separation of the literal layers are inputs.
No independent port marginals or unproved extension witnesses are used.
-/
namespace FourColor.PaletteWordRepair
open TriangularColourFlux SimpleGraph

abbrev Palette := Equiv.Perm Colour
abbrev Script := Fin 3 → Colour

def command (script : Script) (n : ℕ) : Colour :=
  if h : n < 3 then script ⟨n,h⟩ else 3

def walk (initial : Palette) (script : Script) : ℕ → Palette
  | 0 => initial
  | n + 1 => walk initial script n * Equiv.swap (command script n) 3

private theorem swap_hues : ∀ (t : Colour) (a b : Hue), a ≠ b →
    a.castSucc ≠ Equiv.swap t 3 b.castSucc := by decide +kernel

theorem neighbouring_prefixes (initial : Palette) (script : Script)
    (i j : Fin 4) (a b : Hue) (near : i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1)
    (different : a ≠ b) :
    walk initial script i.val a.castSucc ≠ walk initial script j.val b.castSucc := by
  by_cases same : i.val = j.val
  · rw [same]
    exact fun eq => different (Fin.ext
      (congrArg (fun c : Colour => c.val) ((walk initial script j.val).injective eq)))
  · by_cases forward : j.val = i.val + 1
    · rw [forward]
      change walk initial script i.val a.castSucc ≠
        walk initial script i.val (Equiv.swap (command script i.val) 3 b.castSucc)
      exact fun eq => swap_hues _ a b different ((walk initial script i.val).injective eq)
    · have backward : i.val = j.val + 1 := by omega
      rw [backward]
      change walk initial script j.val (Equiv.swap (command script j.val) 3 a.castSucc) ≠
        walk initial script j.val b.castSucc
      exact fun eq => swap_hues _ b a different.symm
        ((walk initial script j.val).injective eq.symm)

def select (r : Fin 3 → Fin 4) : Option (Fin 3) :=
  if (r 0).val<3 then some 0 else if (r 1).val<3 then some 1
  else if (r 2).val<3 then some 2 else none

theorem selected_active : ∀ (r : Fin 3 → Fin 4) (i : Fin 3),
    select r = some i → (r i).val<3 := by decide +kernel

theorem none_inactive : ∀ r : Fin 3 → Fin 4,
    select r = none → ∀ i, r i = 3 := by decide +kernel

variable {V : Type*} (G : SimpleGraph V) (source : G.Coloring Hue)
  (initial : Fin 3 → Palette) (scripts : Fin 3 → Script) (centre : Palette)
  (finish : ∀ i, walk (initial i) (scripts i) 3 = centre)
  (rank : Fin 3 → V → Fin 4)
  (lipschitz : ∀ i, ∀ {v w}, G.Adj v w →
    (rank i v).val ≤ (rank i w).val + 1 ∧ (rank i w).val ≤ (rank i v).val + 1)
  (separate : ∀ i j, i ≠ j → ∀ v w,
    (rank i v).val < 3 → (rank j w).val < 3 → ¬G.Adj v w ∧ v ≠ w)

def value (v : V) : Colour :=
  match select (fun i => rank i v) with
  | some i => walk (initial i) (scripts i) (rank i v).val (source v).castSucc
  | none => centre (source v).castSucc

include separate in
theorem active_value {i : Fin 3} {v : V} (active : (rank i v).val < 3) :
    value G source initial scripts centre rank v =
      walk (initial i) (scripts i) (rank i v).val (source v).castSucc := by
  cases chosen : select (fun j => rank j v) with
  | none =>
    have small := none_inactive _ chosen i
    rw [small] at active
    contradiction
  | some j =>
    have other := selected_active _ j chosen
    have same : i = j := by
      by_contra different
      exact (separate i j different v v active other).2 rfl
    subst j
    simp only [value,chosen]

include finish lipschitz separate in
private theorem one_edge {v w : V} (edge : G.Adj v w) {i : Fin 3}
    (active : (rank i v).val<3) :
    value G source initial scripts centre rank v ≠
      value G source initial scripts centre rank w := by
  rw [active_value G source initial scripts centre rank separate active]
  have right : value G source initial scripts centre rank w =
      walk (initial i) (scripts i) (rank i w).val (source w).castSucc := by
    cases chosen : select (fun j => rank j w) with
    | none =>
      have last := none_inactive _ chosen i
      simp only [value,chosen,last]
      change centre _ = walk (initial i) (scripts i) 3 _
      rw [finish i]
    | some j =>
      have other := selected_active _ j chosen
      have same : i = j := by
        by_contra different
        exact (separate i j different v w active other).1 edge
      subst j
      simp only [value,chosen]
  rw [right]
  exact neighbouring_prefixes (initial i) (scripts i) (rank i v) (rank i w)
    (source v) (source w) (lipschitz i edge) (source.valid edge)

def colouring : G.Coloring Colour := .mk (value G source initial scripts centre rank) (by
  intro v w edge
  cases left : select (fun i => rank i v) with
  | some i =>
    exact one_edge G source initial scripts centre finish rank lipschitz separate edge
      (selected_active _ i left)
  | none =>
    cases right : select (fun i => rank i w) with
    | some i =>
      exact (one_edge G source initial scripts centre finish rank lipschitz separate edge.symm
        (selected_active _ i right)).symm
    | none =>
      simp only [value,left,right]
      exact fun same => source.valid edge
        (Fin.ext (congrArg (fun c : Colour => c.val) (centre.injective same))))

theorem boundary_contract (i : Fin 3) {v : V} (zero : rank i v = 0) :
    colouring G source initial scripts centre finish rank lipschitz separate v =
      initial i (source v).castSucc := by
  have active : (rank i v).val<3 := by rw [zero]; decide
  change value G source initial scripts centre rank v = _
  rw [active_value G source initial scripts centre rank separate active,zero]
  rfl

end FourColor.PaletteWordRepair
