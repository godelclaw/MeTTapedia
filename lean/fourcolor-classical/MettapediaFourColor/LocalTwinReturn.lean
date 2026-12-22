import MettapediaFourColor.LocalTwinCut
import MettapediaFourColor.LocalCapRemote

/-!
# An actual third face without a one-exchange finish

The two cycles of each starting complement exhaust the graph. Every
edge between them is an available mark. Deleting the marks therefore
gives exactly the two shores required by the third-face theorem.
-/

namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor Belt FaceCut
open GoertzelV24FaceOrbitIncidence GoertzelV24OrbitFaceCyclicOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem TwoCycles.separates {V : Type} [Fintype V] {G F H : SimpleGraph V}
    [DecidableRel G.Adj] {x y : V} (t : TwoCycles G F x y)
    (g : Geometry G) (p : Partner G F H x y) : ¬shore G F x y := by
  intro walk
  have flat : ∀ i j, (G \ marks G F).Adj i j →
      (G \ F).Reachable x i = (G \ F).Reachable x j := by
    intro i j e
    apply propext
    exact Classical.byContradiction fun n => e.2
      ((crossing g p t.1 e.1 (t.2 i) (t.2 j)).mpr n)
  exact t.1 ((agrees_off flat walk) ▸ (show (G \ F).Reachable x x from .refl _))

namespace TwinCut

def marked : graph.Dart := ⟨(6,17),input.edge⟩

private theorem five {W : Type} [Fintype W] [DecidableEq W] {J : SimpleGraph W}
    [DecidableRel J.Adj] (c : Slots.Chart J) {a : Fin 5 → W} (walk : c.Around a)
    (u : J.Dart) (start : a 0 = u.fst) (next : a 1 = u.snd) :
    ShortFaces.size c.data.toRotationSystem (face c.data u) = 5 := by
  obtain ⟨d,h⟩ := walk
  have eq : d 0 = u := by
    apply SimpleGraph.Dart.ext
    exact Prod.ext ((h 0).1.trans start) ((h 0).2.1.trans next)
  let R := c.data.toRotationSystem
  have advance (i : Fin 5) : R.phi (d i) = d (i+1) := (h i).2.2
  have cycle := phi_isCycleOn_faceOrbit R (d 0)
  have seed := R.mem_faceOrbit_self (d 0)
  have closed : (R.phi ^ 5) (d 0) = d 0 := by
    simp only [show (5 : ℕ) = 4+1 from rfl, pow_succ',pow_zero,
      Equiv.Perm.mul_apply, Equiv.Perm.one_apply,advance]
    rfl
  have dvd := (cycle.pow_apply_eq seed).mp closed
  unfold ShortFaces.size face
  rw [← eq,orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp dvd with one|done
  · have step := cycle.pow_card_apply seed
    rw [one,pow_one,advance] at step
    have same := congrArg (fun z : J.Dart => z.fst) step
    rw [(h _).1,(h _).1] at same
    exact (u.adj.ne (start.symm.trans (same.symm.trans next))).elim
  exact done

theorem pentagon : ShortFaces.size chart.data.toRotationSystem (face chart.data marked) = 5 :=
  five chart incident.1 marked rfl rfl

theorem opposite :
    ShortFaces.size chart.data.toRotationSystem (face chart.data marked.symm) = 5 :=
  five chart incident.2 marked.symm rfl rfl

/-- The extra face exists on this sphere. Even allowing any mark
on the entire graph, a single exchange from either input fails. -/
theorem remote : Cap.Remote chart.data (field 0) (field 1) marked ∧
    ¬Success graph (field 0) ∧ ¬Success graph (field 1) := by
  have a := (twoCycles 0).separates geometry input
  have b := (twoCycles 1).separates geometry input.symm
  have no := (exact_two 0).1
  have no' := (exact_two 1).1
  have r := Cap.return_of_failure chart.data spherical geometry marked input pentagon no no' a b
  exact ⟨r.remote chart.data input a b,no,no'⟩

end TwinCut
end
end FourColor.Augment.Local
