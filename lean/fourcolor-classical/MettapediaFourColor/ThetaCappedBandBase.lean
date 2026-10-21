import MettapediaFourColor.ThetaCappedBand

/-!
# The terminal geometric cap state has a uniform constructive base

The two collapsed end caps are exactly the alternating annular band.
The identification preserves every vertex and edge at every length.
One complete analytic bit colouring therefore supplies the base state.
-/

namespace FourColor.ThetaCappedBand

open SimpleGraph

set_option backward.isDefEq.respectTransparency false

abbrev BaseV (n : ℕ) := AlternatingAnnularBand.Vertex n 7
abbrev baseGraph (n : ℕ) := AlternatingAnnularBand.graph n 7

def baseCap (n : ℕ) (side : Bool) (v : Cap false) : BaseV n :=
  if zero : v = 0 then .inl side
  else .inr (.inl (side,⟨v.val - 1,by
    have bound : v.val < 9 := v.isLt
    change _ < 8
    omega⟩))

def toBase (n : ℕ) : Vertex false false n → BaseV n
  | .inl (.inl v) => baseCap n false v
  | .inl (.inr v) => baseCap n true v
  | .inr row => .inr (.inr row)

def fromBase (n : ℕ) : BaseV n → Vertex false false n
  | .inl false => .inl (.inl 0)
  | .inl true => .inl (.inr 0)
  | .inr (.inl (false,j)) => .inl (.inl ⟨j.val + 1,by
      have bound : j.val < 8 := j.isLt
      change _ < 9
      omega⟩)
  | .inr (.inl (true,j)) => .inl (.inr ⟨j.val + 1,by
      have bound : j.val < 8 := j.isLt
      change _ < 9
      omega⟩)
  | .inr (.inr row) => .inr row

theorem from_base_cap (n : ℕ) : ∀ side : Bool, ∀ v : Cap false,
    fromBase n (baseCap n side v) = if side then .inl (.inr v) else .inl (.inl v) := by
  intro side v
  cases side <;> fin_cases v <;> rfl

def baseEquiv (n : ℕ) : Vertex false false n ≃ BaseV n where
  toFun := toBase n
  invFun := fromBase n
  left_inv := by
    rintro ((v | v) | row)
    · exact from_base_cap n false v
    · exact from_base_cap n true v
    · rfl
  right_inv := by
    rintro (side | (⟨side,j⟩ | row))
    · cases side <;> rfl
    · cases side <;> fin_cases j <;> rfl
    · rfl

theorem base_cap_adj (n : ℕ) : ∀ side : Bool, ∀ u v : Cap false,
    (baseGraph n).Adj (baseCap n side u) (baseCap n side v) ↔ capAdj false u v := by
  intro side u v
  by_cases hu : u = 0 <;> by_cases hv : v = 0 <;>
    simp [baseGraph,AlternatingAnnularBand.graph,SimpleGraph.fromRel_adj,
      baseCap,hu,hv,AlternatingAnnularBand.rel,capAdj]

theorem base_cross (n : ℕ) : ∀ u v : Cap false,
    ¬ (baseGraph n).Adj (baseCap n false u) (baseCap n true v) := by
  intro u v
  by_cases hu : u = 0 <;> by_cases hv : v = 0 <;>
    simp [baseGraph,AlternatingAnnularBand.graph,SimpleGraph.fromRel_adj,
      baseCap,hu,hv,AlternatingAnnularBand.rel]

theorem base_attach (n : ℕ) (side : Bool) (u : Cap false) (i : Row n) (c : Column) :
    (baseGraph n).Adj (baseCap n side u) (.inr (.inr (i,c))) ↔
      endpoint side i ∧ attach false side u c := by
  by_cases zero : u = 0
  · simp [baseGraph,AlternatingAnnularBand.graph,SimpleGraph.fromRel_adj,
      baseCap,zero,AlternatingAnnularBand.rel,AlternatingAnnularBand.onEnd,endpoint,attach]
  · let j : Fin 8 := ⟨u.val - 1,by
      have bound : u.val < 9 := u.isLt
      omega⟩
    have nonzero : u.val ≠ 0 := fun same => zero (Fin.ext same)
    let paired : Column := AlternatingAnnularBand.pairedColumn j
    have first : (c = paired) ↔ c.val = 2 * (u.val - 1) := by
      rw [Fin.ext_iff]
      rfl
    have value : (paired + 1).val = 2 * (u.val - 1) + 1 := by
      change (2 * (u.val - 1) + 1) % 16 = 2 * (u.val - 1) + 1
      rw [Nat.mod_eq_of_lt]
      have bound : u.val < 9 := u.isLt
      omega
    have second : (c = paired + 1) ↔
        c.val = 2 * (u.val - 1) + 1 := by rw [Fin.ext_iff,value]
    have first' : (c = AlternatingAnnularBand.pairedColumn j) ↔
        c.val = 2 * (u.val - 1) := first
    have second' : (c = AlternatingAnnularBand.pairedColumn j +
        (1 : AlternatingAnnularBand.Column 7)) ↔ c.val = 2 * (u.val - 1) + 1 := second
    have cap : baseCap n side u = .inr (.inl (side,j)) := by
      unfold baseCap
      rw [dite_eq_right zero]
    rw [cap]
    change (baseGraph n).Adj (.inr (.inl (side,j))) (.inr (.inr (i,c))) ↔ _
    simpa [baseGraph,AlternatingAnnularBand.graph,SimpleGraph.fromRel_adj,
      AlternatingAnnularBand.rel,AlternatingAnnularBand.onEnd,
      endpoint,attach,zero,first',second'] using
      (Iff.rfl : (i.val = (if side then n else 0) ∧
        (c.val = 2 * (u.val - 1) ∨ c.val = 2 * (u.val - 1) + 1)) ↔ _)

theorem base_row_adj (n : ℕ) (u v : Row n × Column) :
    (baseGraph n).Adj (.inr (.inr u)) (.inr (.inr v)) ↔ rowAdj u v := by
  constructor
  · rintro ⟨_,forward | backward⟩
    · rcases forward with same | next
      · exact Or.inl same
      · exact Or.inr (Or.inl next)
    · rcases backward with ⟨same,around⟩ | prev
      · exact Or.inl ⟨same.symm,around.symm⟩
      · exact Or.inr (Or.inr prev)
  · intro edge
    have different : u ≠ v := by
      intro same
      subst v
      rcases edge with ⟨_,around⟩ | ⟨next,_⟩ | ⟨prev,_⟩
      · exact (cycleGraph 16).irrefl around
      · omega
      · omega
    refine ⟨fun same => different (Sum.inr.inj (Sum.inr.inj same)),?_⟩
    rcases edge with around | next | prev
    · exact Or.inl (Or.inl around)
    · exact Or.inl (Or.inr next)
    · exact Or.inr (Or.inr prev)

def baseIso (n : ℕ) : graph false false n ≃g baseGraph n where
  toEquiv := baseEquiv n
  map_rel_iff' := by
    rintro ((u | u) | row) ((v | v) | other)
    · exact base_cap_adj n false u v
    · exact ⟨fun edge => (base_cross n u v edge).elim,False.elim⟩
    · exact base_attach n false u other.1 other.2
    · exact ⟨fun edge => (base_cross n v u edge.symm).elim,False.elim⟩
    · exact base_cap_adj n true u v
    · exact base_attach n true u other.1 other.2
    · exact ((baseGraph n).adj_comm _ _).trans (base_attach n false v row.1 row.2)
    · exact ((baseGraph n).adj_comm _ _).trans (base_attach n true v row.1 row.2)
    · exact base_row_adj n row other

noncomputable def baseColouring (n : ℕ) : (graph false false n).Coloring Color :=
  (AlternatingAnnularBand.colouring n 7).comp (baseIso n).toHom

end FourColor.ThetaCappedBand
