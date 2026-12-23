import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportInduction

/-!
# In a rigid family each active edge is a bridge in its own plan
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
open Finset
open scoped Classical
variable {E Z I : Type*} [Fintype E] [Fintype Z] [Fintype I]
variable {a b : E → Z} {L : Z → Prop} {u : I × E → ℝ} {w : Z → ℝ}
def Forest (a b : E → Z) (x : E → ℝ) : Prop :=
  ∀ d, Uses x d → net a b d = 0 → d = 0

omit [Fintype I] in
theorem Rigid.forest (h : Rigid a b u L) (i : I) : Forest a b (slice u i) := by
  intro d hd he
  let c : I × E → ℝ := fun z => if i = z.1 then d z.2 else 0
  have hc : c = 0 := by
    refine h c 0 ?_ (by simp [onLeft]) ?_
    · rintro ⟨j,e⟩ hz
      by_cases hh : i = j
      · subst j
        simpa [c] using hd e hz
      simp [c,hh]
    intro j
    by_cases hh : i = j
    · have hcd : slice c j = d := funext fun e => by simp [slice,c,hh]
      rwa [hcd]
    simp [net,slice,c,hh]
  funext e
  simpa [c] using congrFun hc (i,e)

def omitEdge (x : E → ℝ) (e : E) := fun j => if e = j then 0 else x j

omit [Fintype I] [Fintype Z] in
theorem Forest.bridge {x : E → ℝ} (h : Forest a b x) {e : E} (he : x e ≠ 0) :
    label a b (omitEdge x e) (a e) ≠ label a b (omitEdge x e) (b e) := by
  intro hh
  have ha := route_label a b (omitEdge x e) (a e)
  have hb := route_label a b (omitEdge x e) (b e)
  have hr : Routes a b (omitEdge x e) (unitAt (a e) - unitAt (b e)) := by
    rw [hh] at ha
    simpa using ha.add (hb.scale (-1))
  obtain ⟨d,hd,hn⟩ := hr
  have hc : d + (-1:ℝ) • unitAt e = 0 := by
    refine h _ ?_ ?_
    · intro j hj
      have hne : e ≠ j := by rintro rfl; contradiction
      have hz := hd j (by simp [omitEdge,hj])
      simp [hz,unitAt,hne]
    have ht : net a b (unitAt e) = unitAt (a e) - unitAt (b e) := by
      simp [net,unitAt,ite_smul]
    rw [net_add,net_scale,ht,hn]
    simp
  have hd0 := hd e (by simp [omitEdge])
  have hu := congrFun hc e
  simp [unitAt,hd0] at hu

end Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
