import MettapediaFourColor.LocalSlotRotation

/-! Connectivity, girth and facial walks for a cubic graph given by its three slots. -/
namespace FourColor.Augment.Local.Slots.Chart
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V : Type} {G : SimpleGraph V} (c : Chart G)

theorem connected_by (home : V → ℕ)
    (drop : ∀ i, i = c.start ∨ ∃ t, home (c.port i t) < home i) : G.Connected := by
  have all (i : V) : G.Reachable i c.start := by
    induction i using WellFounded.induction (measure home).wf with
    | _ i ih =>
      rcases drop i with rfl | ⟨t,lt⟩
      · exact .rfl
      have e : G.Adj i (c.port i t) := (c.adj _ _).mpr ⟨t,rfl⟩
      exact e.reachable.trans (ih _ lt)
  let : Nonempty V := ⟨c.start⟩
  exact ⟨fun i j => (all i).trans (all j).symm⟩

theorem geometry_of_slots [Fintype V] [DecidableRel G.Adj]
    (conn : G.Connected) (large : 10 < Fintype.card V)
    (tri : ∀ i a b d, c.port (c.port (c.port i a) b) d ≠ i)
    (quad : ∀ i a b d e, c.port (c.port i a) b = c.port (c.port i d) e →
      i ≠ c.port (c.port i a) b → c.port i a = c.port i d) : Geometry G := by
  classical
  refine ⟨fun i => (degree_instance_independent i _ _).trans (c.cubic i),?_,?_,conn,large⟩
  · intro i j k ij jk ki
    obtain ⟨a,rfl⟩ := (c.adj _ _).mp ij
    obtain ⟨b,rfl⟩ := (c.adj _ _).mp jk
    obtain ⟨d,e⟩ := (c.adj _ _).mp ki
    exact tri i a b d e
  intro i j k l ij jk kl li ne
  obtain ⟨a,rfl⟩ := (c.adj _ _).mp ij
  obtain ⟨b,rfl⟩ := (c.adj _ _).mp jk
  obtain ⟨d,rfl⟩ := (c.adj _ _).mp li.symm
  obtain ⟨e,h⟩ := (c.adj _ _).mp kl.symm
  exact quad i a b d e h.symm ne

variable {n : ℕ} [NeZero n]

def Around [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (a : Fin n → V) : Prop :=
  ∃ d : Fin n → G.Dart, ∀ i, (d i).fst = a i ∧ (d i).snd = a (i+1) ∧
    c.data.toRotationSystem.phi (d i) = d (i+1)

def path (a : Fin n → V) (ports : ℕ) (i : Fin n) : D V :=
  (a i,⟨((ports >>> (2 * i.val)) % 4) % 3,Nat.mod_lt _ (by decide)⟩)

theorem follows [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (a : Fin n → V) (ports : ℕ)
    (test : ∀ i, c.spin (c.flip (path a ports i)) = path a ports (i + 1)) :
    c.Around a := by
  refine ⟨fun i => c.number (path a ports i),fun i => ⟨rfl,?_,?_⟩⟩
  · exact congrArg Prod.fst (test i)
  exact (c.face_step _).trans (congrArg c.number (test i))

end
end FourColor.Augment.Local.Slots.Chart
