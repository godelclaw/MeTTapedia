import MettapediaFourColor.LocalPortRegionRestore

/-!
# Balance for each exterior choice

A partner of F entering at the first mark corresponds to exactly one
partner leaving at the second when every free phase is copied. The
correspondence restricts to each prescribed choice at the outer end of
the remaining spoke. Both sides include partners that already finish.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
namespace Five
variable {w : Fin 5 → V} {a b : Fin 5} {N : SimpleGraph V}


open Cap

abbrev Options (K F : SimpleGraph V) (x y : V) :=
  {H : SimpleGraph V // Partner K F H x y}

omit [DecidableEq V] in
include g in
theorem transfer (s : Site K F x y) (apart : ¬ (K \ F).Reachable x y)
    (t : Site K F i j) :
    ∃ e : Options K F x y ≃ Options K F i j,
      ∀ H, SameFree K F H.val (e H).val x y := by
  obtain ⟨H,p⟩ := s
  obtain ⟨N,q⟩ := t
  have b := apart_at p apart q
  choose f hf using fun h : Options K F x y =>
    (restore g h.property apart ⟨N,q⟩).exists
  choose r hr using fun n : Options K F i j =>
    (restore g n.property b ⟨H,p⟩).exists
  let e : Options K F x y ≃ Options K F i j :=
    { toFun := fun h => ⟨_,(hf h).1⟩
      invFun := fun n => ⟨_,(hr n).1⟩
      left_inv := fun h => by
        apply Subtype.ext
        exact (restore g (hf h).1 b ⟨H,p⟩).unique (hr ⟨_,(hf h).1⟩)
          ⟨h.property,reverse_copy h.property apart (hf h).1 (hf h).2⟩
      right_inv := fun n => by
        apply Subtype.ext
        exact (restore g (hr n).1 apart ⟨N,q⟩).unique (hf ⟨_,(hr n).1⟩)
          ⟨n.property,reverse_copy n.property b (hr n).1 (hr n).2⟩ }
  exact ⟨e,fun h => (hf h).2⟩

abbrev At (K F : SimpleGraph V) (i j z v : V) :=
  {h : Options K F i j // h.val.Adj z v}

variable {m : V}

include sphere g in
theorem balance (u : Local.Rim K (around D) i j k l m)
    (s : Site K F i j) (apart : ¬ (K \ F).Reachable i j)
    (t : Site K F k l) (v : V) :
    ∃ e : At K F i j (around D m i) v ≃ At K F k l (around D m i) v,
      ∀ h, SameFree K F h.val.val (e h).val.val i j := by
  obtain ⟨e,f⟩ := transfer g s apart t
  have c (h : Options K F i j) : h.val.Adj (around D m i) v ↔
      (e h).val.Adj (around D m i) v := by
    have d := retained sphere g u h.property apart (e h).property (f h)
    refine ⟨d v,fun a => ?_⟩
    obtain ⟨w,b⟩ := h.property.second.hit (around D m i)
    exact (e h).property.second.unique (d w b) a ▸ b
  exact ⟨e.subtypeEquiv c,fun h => f h.val⟩

include sphere g in
theorem equal_number (u : Local.Rim K (around D) i j k l m)
    (s : Site K F i j) (apart : ¬ (K \ F).Reachable i j)
    (t : Site K F k l) (v : V) :
    Nat.card (At K F i j (around D m i) v) = Nat.card (At K F k l (around D m i) v) :=
  Nat.card_congr (balance sphere g u s apart t v).choose

end Five

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
