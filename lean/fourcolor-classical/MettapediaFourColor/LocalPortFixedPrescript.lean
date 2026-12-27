import MettapediaFourColor.LocalPortFixedExposed

/-!
# A prescribed two-stage exchange on a six-site boundary
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

namespace Fixed

/-- Swap both pairs except for the finishing move. On that move use
the pair containing zero exactly for an exit at the closing edge. -/
def prescript (last : Bool) (s : Axis) (i j : Fin 6) (m : ℕ) :=
  let near := pass (places i j 0 s.1) 0 s.1
  let far := pass (places i j s.2.1 s.2.2) s.2.1 s.2.2
  if last then (if j = 5 then near m else far m) else near (far m)

def query (last : Bool) (m : ℕ) (s : Axis) (i : Fin 6) :=
  turn s.1 i &&& allOf 5 (List.finRange 6) fun j =>
    if i = j then full 5 else away 5 (turn s.1 j) ||| prescript last s i j m

def layer (last : Bool) (m : ℕ) :=
  m ||| someOf axes (fun s => someOf (if last then [0] else [0,1]) (query last m s))

variable {P : Word 6 → Prop} {m : ℕ}

theorem prescript_sound {w : Word 6} (hw : Anchored w) {s : Axis} (h : s ∈ axes)
    {i j : Fin 6} (hi : Turn w s.1 i) (hj : Turn w s.1 j)
    {last : Bool} (yes : Seen (prescript last s i j m) w) :
    ∃ t, Anchored t ∧ Seen m t ∧ Dual.Fits w t s.1 i j i j := by
  obtain ⟨_,u,v,l,r,b⟩ := pairs s h
  obtain ⟨ok,good⟩ := safe_pairs hw s h hi hj
  have zero := keep hw i j _ _ ok
  simp only [prescript] at yes
  split at yes
  · split at yes
    · exact ⟨_,zero,(seen_pass hw i j u ok m).mp yes,
        fits_by_side _ _ _ _ (adjust_legal i j _ _ _ l)⟩
    exact ⟨_,keep hw _ _ _ _ good,(seen_pass hw i j v good m).mp yes,
      fits_by_side _ _ _ _ (adjust_legal i j _ _ _ r)⟩
  rw [seen_pass hw i j u ok,seen_pass zero i j v good] at yes
  exact ⟨_,keep zero _ _ _ _ good,yes,fits_by_side w i j _ (combine i j _ _ _ l r b)⟩

theorem layer_sound (last : Bool) (prior : Sound P m) : Sound P (layer last m) := by
  intro w hw h
  rw [layer,seen_or,seen_some] at h
  rcases h with done|⟨s,hs,r⟩
  · exact prior _ hw done
  obtain ⟨i,_,yes⟩ := (seen_some _ _ _).mp r
  have nz := (pairs s hs).1
  rw [query,seen_and,seen_turn w hw _ nz,seen_all] at yes
  intro W finite H z disk p hp read
  obtain ⟨j,ne,y,b⟩ := disk p s.1 i (read.symm ▸ yes.1)
  have pick := yes.2 j (List.mem_finRange _)
  rw [ite_eq_right ne.symm,seen_or,seen_away,seen_turn w hw _ nz] at pick
  have at_j : Turn w s.1 j := read ▸ y
  obtain ⟨t,zero,mem,fits⟩ :=
    prescript_sound hw hs yes.1 at_j (pick.resolve_left (not_not.mpr at_j))
  obtain ⟨q,r,e⟩ := Dual.realize (t := t) hp nz b b (read.symm ▸ fits)
  obtain ⟨u,path,done⟩ := prior t zero mem disk q (Vertex.route_proper hp r) e
  exact ⟨u,r.trans path,done⟩

end Fixed

end
end FourColor.Augment.Local.Port.Wheel.Parallel
