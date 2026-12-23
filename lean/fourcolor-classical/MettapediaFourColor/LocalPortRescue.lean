import MettapediaFourColor.LocalPortReturn
import MettapediaFourColor.LocalPortTransfer

/-!
# An actual escape from an entire locked class

The first mark is the common edge of two pentagons. Keep the first
matching and use its other edge on the first pentagon. The general
transport theorem connects the exact two pairs. No new search
certificate is used for this change of opening.
-/
namespace FourColor.Augment.Local.ReturnMap
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder Port
open FourColor.Augment.Local.Port.Dual
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

def start : graph.Dart := ⟨(1,3),paired.edge⟩
def target : graph.Dart := ⟨(2,0),shifted.rev.edge⟩
def cap := left chart.data start

theorem same_cap : left chart.data target = cap ∧ (rim chart.data cap).card = 5 := by
  obtain ⟨d,h⟩ := first_facial
  have a : d 0 = start := by
    apply SimpleGraph.Dart.ext
    exact Prod.ext (h 0).1 (h 0).2.1
  have b : d 3 = target := by
    apply SimpleGraph.Dart.ext
    exact Prod.ext (h 3).1 (h 3).2.1
  let R := chart.data.toRotationSystem
  have advance (i : Fin 5) : R.phi (d i) = d (i+1) := (h i).2.2
  have step (i : Fin 5) : left chart.data (d (i+1)) = left chart.data (d i) :=
    (congrArg (left chart.data) (advance i).symm).trans (dartOrbitFace_phi_eq R (d i))
  refine ⟨?_,?_⟩
  · rw [← b,cap,← a]
    exact (step 2).trans ((step 1).trans (step 0))
  have cycle := phi_isCycleOn_faceOrbit R (d 0)
  have seed := R.mem_faceOrbit_self (d 0)
  have closed : (R.phi ^ 5) (d 0) = d 0 := by
    simp only [show (5 : ℕ) = 4+1 from rfl, pow_succ',pow_zero,
      Equiv.Perm.mul_apply, Equiv.Perm.one_apply,advance]
    rfl
  have dvd := (cycle.pow_apply_eq seed).mp closed
  unfold rim cap left
  rw [← a,orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp dvd with one|done
  · have eq := cycle.pow_card_apply seed
    rw [one,pow_one,advance] at eq
    have same := congrArg (fun z : graph.Dart => z.fst) eq
    rw [(h _).1,(h _).1] at same
    exact (start.adj.ne same.symm).elim
  exact done

theorem transport : Tour chart.data cap (start,duet (M 0) (M 1))
    (target,duet (M 0) (M 2)) :=
  partners spherical geometry (by rw [same_cap.2]; decide) rfl same_cap.1 paired shifted.rev

theorem rescued : Port.Locked graph 1 3 (duet (M 0) (M 1)) ∧
    Escape chart.data cap start (duet (M 0) (M 1)) :=
  ⟨trapped,Escape.before transport (escape_here (fun t => escape (locked_swap t)))⟩

/-- This conclusion names every integration of the trapped start. The
restoration is available in that very class on the punctured sphere. -/
theorem disk_escape {p} (b : Reads chart.data 1 3 p (duet (M 0) (M 1))) :
    ∃ q, Vertex.Route (disk chart.data cap) p q ∧ Missing chart.data cap q := by
  have s : Model chart.data cap p start (duet (M 0) (M 1)) :=
    ⟨rfl,entry (paired.flow geometry).toSingle,p,b,fun _ _ => rfl⟩
  exact (escape_iff spherical geometry (by rw [same_cap.2]; decide) s).mp rescued.2

end
end FourColor.Augment.Local.ReturnMap
