import Mettapedia.Combinatorics.WitnessRigidity.InterleavingClassify

/-!
# Comparison by reversing the roles in one game
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Interleaving
open Set
open scoped Classical
universe u v
variable {X : Type u} {Y : Type v}
variable {g : Tree X} {h : Tree Y} {R : X → Y → Prop}
variable {a : Profile X} {b : Profile Y} {p : X → Prop} {q : Y → Prop}
variable {f : Tree X}
namespace Tree

def dual : Tree X → Tree X
  | .done x => .done x
  | .choose a f => .reveal a (fun i => (f i).dual)
  | .reveal a f => .choose a (fun i => (f i).dual)

@[simp] theorem dual_dual (g : Tree X) : g.dual.dual = g := by
  induction g with
  | done x => rfl
  | choose a _ ih => simp [dual,ih]
  | reveal a _ ih => simp [dual,ih]

theorem dual_force (g : Tree X) (p : X → Prop) :
    g.dual.guarantees p ↔ ¬g.guarantees (fun x => ¬p x) := by
  induction g with
  | done x => simp [dual,guarantees]
  | choose a _ ih => simp [dual,guarantees,ih]
  | reveal a _ ih => simp [dual,guarantees,ih]

@[simp] theorem dual_profile (g : Tree X) : g.dual.summary = g.summary.dual :=
  Profile.ext (dual_force g)

end Tree

def Compares (R : X → Y → Prop) (g : Tree X) (h : Tree Y) := Joint R g.dual h

theorem copy (g : Tree X) : Compares Eq g g := by
  induction g with
  | done x => exact .endAt rfl
  | choose a _ ih => exact .seeLeft (fun i => .right i (ih i))
  | reveal a _ ih => exact .seeRight (fun i => .left i (ih i))

theorem respects (hs : Compares Eq g f) (hp : g.summary p) : f.summary p := by
  have hh : ∀ q, g.dual.summary.dual q → f.summary q := Profile.eq_crosses.mp (Joint.cross hs)
  exact hh p (by simpa using hp)

end Mettapedia.Combinatorics.WitnessRigidity.Interleaving
