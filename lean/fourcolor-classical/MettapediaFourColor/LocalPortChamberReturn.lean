import MettapediaFourColor.LocalPortChamberNames
import MettapediaFourColor.LocalPortChallenge
import MettapediaFourColor.LocalPortJoin

/-!
# Two incompatible returns to the same word

In either starting word, returning the distinguished spoke to
3 or 5 would immediately permit a filling. The only other return
is to 1. The two switches both yield the literal word 032123.
One joins the even corners 0,2 and the other joins the odd corners
1,3 using the same colour difference.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Six (signature PairAt cuts cuts_valid fixed_pair)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p : W → Ink} {z : Fin 6 → W} {w : Word 6}
  {S : Finset (W → Ink)}


open Crown (ink)
open PlanarCuts (Pair sweep)

private theorem test :
    ∀ i, Turn (seed i) (ink 2) (place i) ∧
      interval (seed i) (ink 2) (place i) 1 = meet ∧
      ∀ j, bit (ink 2) (seed i (place i)) ≠ bit (ink 2) (seed i j) →
        ¬ Fill (interval (seed i) (ink 2) (place i) j) → j = 1 := by
  decide +kernel

abbrev Trapped (H : SimpleGraph W) (z : Fin 6 → W) (p : W → Ink) :=
  ∀ q, Vertex.Route H p q → ¬ Fill (q ∘ z)

variable [Finite W]

theorem force (disk : PlanarCuts H z) (ok : Vertex.Proper H p)
    (no : Trapped H z p) (i : Bool) (atSeed : p ∘ z = seed i) :
    ∃ q, sweep H (ink 2) p q ∧ q ∘ z = meet ∧ Pair H q (ink 2) z 1 (place i) := by
  obtain ⟨turn,ends,only⟩ := test i
  rw [← atSeed] at turn ends only
  have nz : ink 2 ≠ 0 := by decide +kernel
  obtain ⟨m,r,_⟩ := disk.read (p := p) (a := ink 2)
  obtain ⟨q,path,h⟩ := (disk.exact_mask ok nz r).mp (r.1.arc turn)
  rw [PlanarCuts.paint_arc] at h
  have pick : m (place i) = 1 :=
    only _ (r.1.reversed _ ((r.1.moved _).mpr turn)) (h ▸ no q (path.route nz))
  refine ⟨q,path,by rw [h,pick,ends],?_⟩
  apply PlanarCuts.Pair.symm
  exact ((PlanarCuts.keep ok nz path r).2 _ _).mpr
    ⟨pick,(by decide : ∀ i, place i ≠ 1) i⟩

theorem arrive (disk : PlanarCuts H z) (ok : Vertex.Proper H p)
    (no : Trapped H z p) (i : Bool) :
    ∃ q, Vertex.Route H p q ∧ q ∘ z = meet ∧ Pair H q (ink 2) z 1 (place i) := by
  have one := (routes disk.divides ok disk.rim).resolve_left (fun ⟨q,path,h⟩ => no q path h)
  obtain ⟨q,path,h⟩ := one (slot i)
  have cq := Vertex.route_proper ok path
  have s := same_seed (fun j => cq (disk.rim j)) (no q path) i h
  obtain ⟨r,toR,t⟩ := start cq i s
  have e := path.trans toR
  obtain ⟨u,last,b,c⟩ := force disk (Vertex.route_proper ok e)
    (fun _ f => no _ (e.trans f)) i t
  exact ⟨u,e.trans (last.route (by decide +kernel)),b,c⟩

omit [Finite W] in
theorem different {q : W → Ink} (disk : PlanarCuts H z) (ok : Vertex.Proper H p)
    (one : Pair H p (ink 2) z 1 0) (two : Pair H q (ink 2) z 1 2) :
    ¬sweep H (ink 2) p q := by
  intro path
  obtain ⟨m,r,_⟩ := disk.read (p := p) (a := ink 2)
  have t := PlanarCuts.keep ok (by decide +kernel : ink 2 ≠ 0) path r
  exact (by decide : (0 : Fin 6) ≠ 2) (((r.2 _ _).mp one).1.symm.trans ((t.2 _ _).mp two).1)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber
