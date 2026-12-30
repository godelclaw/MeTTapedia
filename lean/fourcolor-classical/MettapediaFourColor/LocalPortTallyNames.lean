import MettapediaFourColor.LocalPortTallySlice
import MettapediaFourColor.LocalPortExpose

/-!
# Transport of named fibres with the isolated colour fixed
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x i j : W} {p q : W → Ink}
  {a b c d e : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)}


theorem permute {u v w y : Ink} (h : Names a b c d) (k : Names u v w y) :
    ∃ r : Equiv.Perm Ink, r a = u ∧ r b = v ∧ r c = w ∧ r d = y := by
  let f (i j k a b c d x : Ink) := if x = i then a else if x = j then b else
    if x = k then c else d
  let r : Equiv.Perm Ink :=
    { toFun := f a b c u v w y
      invFun := f u v w a b c d
      left_inv := by
        intro z
        rcases h.cover z with l|l|l|l <;>
          simp [f,l,h.ab.symm,h.ac.symm,h.ad.symm,h.bc.symm,h.bd.symm,h.cd.symm,
            k.ab.symm,k.ac.symm,k.ad.symm,k.bc.symm,k.bd.symm,k.cd.symm]
      right_inv := by
        intro z
        rcases k.cover z with l|l|l|l <;>
          simp [f,l,h.ab.symm,h.ac.symm,h.ad.symm,h.bc.symm,h.bd.symm,h.cd.symm,
            k.ab.symm,k.ac.symm,k.ad.symm,k.bc.symm,k.bd.symm,k.cd.symm] }
  exact ⟨r,by simp [r,f,h.ab.symm,h.ac.symm,h.ad.symm,h.bc.symm,h.bd.symm,h.cd.symm]⟩

theorem renames [Finite W] (k : Moment.Closed (holeAt G x) S) (hp : p ∈ S) (r : Equiv.Perm Ink) :
    r ∘ p ∈ S := by
  induction r using Equiv.Perm.swap_induction_on with
  | one => exact hp
  | swap_mul r u v _ ih => exact along k ih (Port.Dual.swap_route (k.good _ ih) u v)

def change (x : W) (r : Equiv.Perm Ink) (t : Ink) (p : W → Ink) : W → Ink :=
  Function.update (r ∘ p) x t

theorem change_inj (x : W) (r : Equiv.Perm Ink) (t : Ink) (h : p x = q x)
    (e : change x r t p = change x r t q) : p = q := by
  funext i
  by_cases a : i = x
  · exact a.symm ▸ h
  apply r.injective
  simpa only [change,Function.update_of_ne a,Function.comp_apply] using congrFun e i

theorem change_row [Finite W] {t u : Ink} (l : Locked G x z S)
    (hp : p ∈ rows S x z a b c d t) (r : Equiv.Perm Ink) :
    change x r u p ∈ rows S x z (r a) (r b) (r c) (r d) u := by
  obtain ⟨h,_,m⟩ := mem_rows.mp hp
  have y := renames l.closed h r
  have k (i : Fin 5) : change x r u p (z i) = r (p (z i)) :=
    Function.update_of_ne (l.ring.center i).ne.symm _ _
  have f {i j : Ink} := @Function.Injective.ne _ _ _ r.injective i j
  refine mem_rows.mpr ⟨along l.closed y (Moment.isolated (G := G) (I := (· = x))
    (u := x) rfl _ u),Function.update_self ..,⟨⟨f m.ab,f m.ac,f m.ad,f m.bc,f m.bd,f m.cd⟩,
      ?_,?_,?_,?_,?_⟩⟩
  all_goals rw [k]; first | rw [m.first] | rw [m.gap] | rw [m.second] | rw [m.left] | rw [m.right]

theorem change_sign [Fintype W] (G : SimpleGraph W) (x : W)
    (r : Equiv.Perm Ink) (t : Ink) (p : W → Ink) (a : Ink) :
    sign G x (change x r t p) (r a) = sign G x p a := by
  have h : tone x (change x r t p) (r a) = tone x p a := by
    funext j
    simp only [tone, change]
    apply propext
    apply and_congr_right
    intro k
    rw [Function.update_of_ne k,Function.comp_apply,r.apply_eq_iff_eq]
  simp only [sign,weight,h]

end
end FourColor.Augment.Local.Port.Vertex.Tally
