import Mettapedia.Combinatorics.WitnessRigidity.ServiceGapUpper

/-!
# A five-pool obstruction to integral equality
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ServiceGap
open Finset Service SpliceMasks ServiceChoice
open scoped Classical BigOperators

noncomputable section


abbrev Bits := Bool × Bool × Bool

def data (b : Bits) : Choice := ![b.1,b.2.1,b.2.2]

def outcome (p : Fin 3 → Bool → Symbol) (b : Bits) : Tile :=
  fun i => (data b i, p i (data b i))

def used (M : Rule 3) (u : Tile) := M (fun i => (u i).2) = fun i => (u i).1

def coexist (u v : Tile) :=
  (∀ i, u i = v i) ∨ ∃ i, (u i).1 = (v i).1 ∧ (u i).2 ≠ (v i).2

instance (u v : Tile) : Decidable (coexist u v) := by unfold coexist; infer_instance

theorem used_coexist {M : Rule 3} (h : Separated M) {u v : Tile}
    (hu : used M u) (hv : used M v) : coexist u v := by
  unfold used at hu hv
  by_cases he : (fun i => (u i).2) = (fun i => (v i).2)
  · left
    rw [he] at hu
    exact fun i => Prod.ext (congrFun (hu.symm.trans hv) i) (congrFun he i)
  obtain ⟨i,hi,hc⟩ := h _ _ he
  rw [hu,hv] at hc
  exact Or.inr ⟨i,hc,hi⟩

theorem used_pool {M : Rule 3} (h : Separated M) (p : Fin 3 → Bool → Symbol) :
    ∃ b : Bits, used M (outcome p b) := by
  obtain ⟨x,hx,_⟩ := h.resolves p
  let b := (M x 0,M x 1,M x 2)
  have he : data b = M x := by funext i; fin_cases i <;> rfl
  refine ⟨b,?_⟩
  change M (fun i => p i (data b i)) = data b
  rw [he,show (fun i => p i (M x i)) = x from funext hx]

def last : Tile := fun _ => (true,2)
def mid (b : Bits) := outcome (fun _ _ => 1) b
def edge (i : Fin 3) (b : Bits) :=
  outcome (fun j c => if c then (if j = i then 0 else 2) else 1) b

def allowed (u v : Tile) := onTile penalty v < 14 ∧ coexist last v ∧ coexist u v

instance (u v : Tile) : Decidable (allowed u v) := by unfold allowed; infer_instance

theorem final_forced : ∀ b : Bits, onTile penalty (outcome (fun _ _ => 2) b) < 14 →
    b = (true,true,true) := by
  decide

theorem pair_conflict : ∀ b : Bits, onTile penalty (mid b) < 14 → coexist last (mid b) →
    ∃ i j : Fin 3, ∀ e f : Bits, allowed (mid b) (edge i e) → allowed (mid b) (edge j f) →
      ¬coexist (edge i e) (edge j f) := by
  decide

end

end Mettapedia.Combinatorics.WitnessRigidity.ServiceGap
