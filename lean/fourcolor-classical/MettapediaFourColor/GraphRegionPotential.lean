import MettapediaFourColor.GraphWalkIntegral
import Mathlib.Tactic.Abel

/-! Zero periods on a connected induced region supply an actual vertex potential. -/
namespace FourColor.GraphRegionPotential

open SimpleGraph CycleFaceStokes

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V A : Type*} [AddCommGroup A] {G : SimpleGraph V}

theorem exists_potential (inside : V → Prop)
    (connected : (G.induce {v | inside v}).Connected) (w : G.Dart → A)
    (reverse : ∀ d, w d.symm = -w d)
    (periods : ∀ (v : V) (p : G.Walk v v),
      (∀ u, u ∈ p.support → inside u) → integral w p = 0) :
    ∃ a : {v // inside v} → A, ∀ (d : G.Dart) (first : inside d.fst)
      (last : inside d.snd), a ⟨d.snd,last⟩ - a ⟨d.fst,first⟩ = w d := by
  classical
  let root : {v // inside v} := Classical.choice connected.nonempty
  let local_path (v : {v // inside v}) := Classical.choice (connected.preconnected root v)
  let inclusion := (SimpleGraph.Embedding.induce (G := G) {v | inside v}).toHom
  let path (v : {v // inside v}) : G.Walk root.val v.val := (local_path v).map inclusion
  have supported_path (v : {v // inside v}) :
      ∀ u, u ∈ (path v).support → inside u := by
    intro u member
    change u ∈ ((local_path v).map inclusion).support at member
    rw [Walk.support_map] at member
    obtain ⟨z,_,equal⟩ := List.mem_map.mp member
    exact equal ▸ z.property
  let a (v : {v // inside v}) := integral w (path v)
  refine ⟨a,?_⟩
  intro d first last
  let before : G.Walk root.val d.fst := path ⟨d.fst,first⟩
  let after : G.Walk root.val d.snd := path ⟨d.snd,last⟩
  let loop : G.Walk root.val root.val := before.append (after.reverse.cons d.adj)
  have supported_loop : ∀ u, u ∈ loop.support → inside u := by
    intro u member
    change u ∈ (before.append (after.reverse.cons d.adj)).support at member
    simp only [Walk.mem_support_append_iff,Walk.support_cons,List.mem_cons,
      Walk.support_reverse,List.mem_reverse] at member
    change u ∈ before.support ∨ u = d.fst ∨ u ∈ after.support at member
    rcases member with in_before | rest
    · exact supported_path ⟨d.fst,first⟩ u in_before
    · rcases rest with equal | in_after
      · exact equal.symm ▸ first
      · exact supported_path ⟨d.snd,last⟩ u in_after
  have zero := periods root.val loop supported_loop
  change integral w (before.append (after.reverse.cons d.adj)) = 0 at zero
  rw [GraphWalkIntegral.append,GraphWalkIntegral.cons,
    CycleFaceStokes.reverse_integral w reverse] at zero
  change a ⟨d.fst,first⟩ + (w d + -a ⟨d.snd,last⟩) = 0 at zero
  apply sub_eq_zero.mp
  calc
    a ⟨d.snd,last⟩ - a ⟨d.fst,first⟩ - w d =
        -(a ⟨d.fst,first⟩ + (w d + -a ⟨d.snd,last⟩)) := by abel
    _ = 0 := by rw [zero,neg_zero]

end
end FourColor.GraphRegionPotential
