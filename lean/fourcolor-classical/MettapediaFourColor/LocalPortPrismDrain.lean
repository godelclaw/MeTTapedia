import MettapediaFourColor.LocalPortPrismGate

/-!
# An exit from a region of arbitrary size

Every nonempty part must have a vertex with enough neighbours
outside that part. Remove such a vertex last in the route. An
opening that reaches it can leave immediately. Each step retains
the actual complete output field for the next step.
-/
namespace FourColor.Augment.Local.Port.Dual.Prism
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {n : ℕ} [NeZero n]
  {z : Fin n → W} {i j b c d e f : Fin n} {a : Ink}
open SimpleGraphDartRotation Moment
variable {R : Data H} {x : W}

abbrev At (H : SimpleGraph W) (x : W) (p : W → Ink) :=
  Vertex.Proper (erase H (· = x)) p

variable [DecidableEq W]

inductive Run (H : SimpleGraph W) (x : W) (p : W → Ink) :
    ℕ → W → (W → Ink) → Prop
  | start : Run H x p 0 x p
  | advance {k y u t b} : Run H x p k y u → At H y u →
      Rounds (erase H (· = y)) 2 u t → H.Adj y b →
      Moment.Defect H y b (Function.update t y (t b)) →
      Run H x p (k+1) b (Function.update t y (t b))
  | finish {k y u t c} : Run H x p k y u → At H y u →
      Rounds (erase H (· = y)) 2 u t → Vertex.Proper H (Function.update t y c) →
      Run H x p (k+1) y (Function.update t y c)

def Exit (H : SimpleGraph W) (s : Finset W) (x : W) (p : W → Ink) :=
  ∃ k y q, k ≤ s.card ∧ Run H x p k y q ∧ At H y q ∧ (y ∉ s ∨ Vertex.Proper H q)

variable [H.LocallyFinite] [DecidableRel H.Adj] {s : Finset W}

def Loose (H : SimpleGraph W) [H.LocallyFinite] [DecidableRel H.Adj] (s : Finset W) :=
  ∀ t ⊆ s, t.Nonempty → ∃ y ∈ t, 5 ≤ H.degree y ∧ H.degree y ≤ 8 ∧
    (offers (H.degree y)).card * (neighbours H t y).card < H.degree y

variable [Finite W]

theorem drain (geo : WheelGeometricDomain.Data R)
    (disks : ∀ {k} [NeZero k] {y}, H.degree y = k → 5 ≤ k → k ≤ 8 → LocalCuts H R y k)
    (loose : Loose H s) (ok : At H x p) : Exit H s x p := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases start : x ∈ s
    · obtain ⟨y,ys,lo,hi,room⟩ := loose s (Finset.Subset.refl _) ⟨x,start⟩
      have sub : s.erase y ⊆ s := Finset.erase_subset _ _
      obtain ⟨k,w,u,bound,path,ready,last⟩ := ih (s.erase y) (Finset.erase_ssubset ys)
        (fun t l => loose t (l.trans sub))
      have small := Finset.card_lt_card (Finset.erase_ssubset ys)
      by_cases endHere : w ∉ s ∨ Vertex.Proper H u
      · exact ⟨k,w,u,by omega,path,ready,endHere⟩
      push Not at endHere
      have same : w = y := by
        by_contra diff
        exact endHere.2 (last.resolve_left (not_not.mpr (Finset.mem_erase.mpr ⟨diff,endHere.1⟩)))
      subst w
      have : NeZero (H.degree y) := ⟨by omega⟩
      obtain ⟨v,e⟩ := (H.degree_pos_iff_exists_adj y).mp (by omega)
      obtain ⟨z,rim,_⟩ := RimAt.around geo (k := H.degree y) rfl e
      obtain ⟨t,round,next⟩ := outward rim (disks rfl lo hi) lo hi room ready
      rcases next with ⟨c,good⟩|⟨b,bs,adj,defect⟩
      · exact ⟨k+1,y,_,by omega,.finish path ready round good,
          fun _ _ h => good h.2.2,.inr good⟩
      exact ⟨k+1,b,_,by omega,.advance path ready round adj defect,
        fun i j h hit => by
          rcases defect.2 h.2.2 hit with ⟨_,eq⟩|⟨eq,_⟩
          · exact h.2.1 eq
          exact h.1 eq,.inl bs⟩
    exact ⟨0,x,p,Nat.zero_le _,.start,ok,.inl start⟩

end
end FourColor.Augment.Local.Port.Dual.Prism
