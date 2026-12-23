import MettapediaFourColor.LocalPortUncross
import MettapediaFourColor.LocalPortShorterNine

/-!
# An alternative opening at every size from four to eight

Choose four consecutive sites. Free a colour on them with at
most one component exchange. Insert a position after these four,
and any remaining positions at the end, avoiding the freed colour.
The first five positions of the longer word now admit the three-gap
argument. Projection keeps the original colouring throughout.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {a : Ink}
  {k : ℕ} [NeZero k] {z : Fin k → W} {i j l r : Fin k}

namespace PlanarCuts


open Nine

private def stretch (lo : 4 ≤ k) (hi : k ≤ 8) : Insertion k 9 where
  pos i := ⟨if i.val < 4 then i.val else i.val+1,by split <;> omega⟩
  block j := ⟨if j.val < 4 then j.val else min (k-1) (j.val-1),by split <;> omega⟩
  bound := by
    intro i j
    simp only [Fin.le_def]
    split_ifs <;> omega
  left := by
    intro i
    apply Fin.ext
    dsimp
    split_ifs <;> omega

theorem alternative [Finite W] (d : PlanarCuts H z) (ok : Vertex.Proper H p)
    (lo : 4 ≤ k) (hi : k ≤ 8) :
    ∃ r, Vertex.Route H p r ∧ Away (r ∘ z) := by
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  let c : Fin k := ⟨2,by omega⟩
  let e : Fin k := ⟨3,by omega⟩
  have ord : Ordered a b c e := .inl
    ⟨Nat.zero_lt_one,Nat.lt_succ_self 1,Nat.lt_succ_self 2⟩
  obtain ⟨q,h,x,na,nb,nc,ne⟩ := d.omit_four ok ord
  have path : Vertex.Route H p q := h.elim (fun t => t.symm ▸ .refl) Relation.ReflTransGen.single
  let s : Fin 5 → Fin k := ![a,b,c,e,e]
  have first : a = 0 := rfl
  have second : b = 1 := Fin.ext (by
    rw [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < k)])
  let t := stretch lo hi
  have keep : t.pos 1 = 1 := by rw [← second]; rfl
  have slots (u : Fin k) (v) (uv : t.pos u = five v) : ∃ t, s t = u := by
    have low : u.val < 4 := by
      have f := congrArg Fin.val uv
      simp only [t,stretch,five,Fin.val_castSucc] at f
      split at f <;> omega
    rcases (show u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 by omega) with f|f|f|f
    · exact ⟨0,Fin.ext f.symm⟩
    · exact ⟨1,Fin.ext f.symm⟩
    · exact ⟨2,Fin.ext f.symm⟩
    exact ⟨3,Fin.ext f.symm⟩
  have no (u : Fin 5) : (q ∘ z) (s u) ≠ x := by
    fin_cases u
    · exact na
    · exact nb
    · exact nc
    · exact ne
    exact ne
  obtain ⟨r,y,g⟩ := Nine.project d t (Vertex.route_proper ok path) keep
    (s := s) first second slots no
  exact ⟨r,path.trans y,g⟩

end PlanarCuts


end
end FourColor.Augment.Local.Port.Dual
