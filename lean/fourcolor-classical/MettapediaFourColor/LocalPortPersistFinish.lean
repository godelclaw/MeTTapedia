import MettapediaFourColor.LocalPortPersistSplit

/-!
# Every legal mark can follow the last round to the same target
-/
namespace FourColor.Augment.Local.Port.Dual.Persist
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Moment.Chamber.Layer.Batch
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {W : Type} {G : SimpleGraph W} {p q r : W → Ink} {d m : Ink} {x y : W} {N : Finset W}

theorem finish [Finite W] (ring : Ring G x N) (step : Round (Hole G x) p q d)
    (miss : ∀ i ∈ N, q i ≠ m) (s : Alone N p y) :
    Vertex.Route (Spoke G x y) (put x p (p y)) (put x q m) := by
  let z := first p q d m
  have work : Round (Hole G x) p z d := partial_round step m
  have free : Vertex.Proper G (put x z m) := by
    apply restore work.last
    intro i e
    dsimp only [z,first]
    split
    · exact miss i ((ring i).mpr e)
    · exact fun h => by rename_i n; exact n (.inl h)
  have f : Vertex.Proper (Spoke G x y) (put x z m) :=
    fun _ _ e => free (spoke_le e)
  have complete : Vertex.Proper G (put x q m) :=
    restore step.last (fun i e => miss i ((ring i).mpr e))
  have rest : Round G (put x z m) (put x q m) d := by
    refine ⟨step.nz,free,complete,fun i => ?_⟩
    by_cases atx : i = x
    · exact .inl (by simp [put,atx])
    simp only [put,ite_eq_right atx,z,first]
    split
    · exact .inl rfl
    · exact step.step i
  refine Relation.ReflTransGen.trans ?_ (rest.restrict spoke_le).route
  by_cases onPair : samePair d m (p y)
  · apply Round.route (d := d)
    refine ⟨step.nz,at_spoke ring step.start s,f,fun i => ?_⟩
    by_cases atx : i = x
    · simpa only [put,atx,ite_true] using (show p y = m ∨ p y + d = m from onPair)
    simpa only [put,ite_eq_right atx] using work.step i
  have r := lift_round ring work s (clean step s onPair)
  exact r.route.trans (reset r.last f)

end
end FourColor.Augment.Local.Port.Dual.Persist
