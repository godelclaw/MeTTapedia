import MettapediaFourColor.LayerRoutes
import MettapediaFourColor.LayerExamples

/-! # Two individually feasible but incompatible hinge requests

The paths 0,2,10 and 7,12,11,18 have opposite parities. The endpoints
of each path share one phase. Both paths lie in odd-numbered layers.
-/
namespace FourColor.Layer
open SimpleGraph Examples Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V : Type} {G : SimpleGraph V} {h : V → ℕ} {q : V → F2}

theorem separate_layers (l : Levels G h) (q : V → F2)
    (x y : V) (different : h x ≠ h y) (same : bit h x = bit h y) :
    ∃ f, answers G (bit h) q f [⟨x,y,true⟩] := by
  let c (v : V) := if h v = h x then q x + q y else 0
  have keep : Same G (bit h) c := by
    intro u v e
    unfold c
    rw [(l.within e.1).mp e.2]
  obtain ⟨f,eq⟩ := (factors G _ _).mp keep
  refine ⟨f,(answers_iff G _ _ _ _).mpr ?_⟩
  simp [passes,accepts,← eq,c,same,different.symm]

variable [Fintype V] [DecidableRel G.Adj] (e : V ≃ Fin turn19.n)
    (read : turn19.Reads G e)
local notation "v" => (fun i : Fin 19 => e.symm i)
local notation "p" => bit (Profile.height e)

include read in
theorem coupled (a : Alternates G p q) :
    (∃ f, answers G p q f [⟨v 0,v 7,true⟩]) ∧
    (∃ f, answers G p q f [⟨v 10,v 18,true⟩]) ∧
    ¬ ∃ f, answers G p q f [⟨v 0,v 7,true⟩,⟨v 10,v 18,true⟩] := by
  have l := (Profile.sound read turn19_checked).1
  have ht (i : Fin 19) : Profile.height e (v i) = turn19.level i.val := by
    simp [Profile.height]
  constructor
  · apply separate_layers l q
    · rw [ht,ht]; decide +kernel
    · unfold bit; rw [ht,ht]; decide +kernel
  constructor
  · apply separate_layers l q
    · rw [ht,ht]; decide +kernel
    · unfold bit; rw [ht,ht]; decide +kernel
  rw [joint G _ _ a]
  rintro ⟨r,alt,hits⟩
  have hor (i j : Fin 19) (edge : j.val ∈ turn19.row i.val)
      (same : turn19.level i.val = turn19.level j.val) : r (v i) ≠ r (v j) := by
    apply alt
    refine ⟨(read.edge _ _).mpr ?_,?_⟩
    · simpa only [Equiv.apply_symm_apply] using edge
    · unfold bit
      rw [ht,ht,same]
  have first := congrArg Prod.snd ((hits _ (List.mem_cons_self)).mpr rfl)
  have last := congrArg Prod.snd ((hits _ (List.mem_cons_of_mem _ List.mem_cons_self)).mpr rfl)
  have two : ∀ a b c : F2, a ≠ b → b ≠ c → a = c := by decide +kernel
  have far := two _ _ _
    (hor 0 2 (by decide +kernel) (by decide +kernel))
    (hor 2 10 (by decide +kernel) (by decide +kernel))
  have near := two _ _ _
    (hor 7 12 (by decide +kernel) (by decide +kernel))
    (hor 12 11 (by decide +kernel) (by decide +kernel))
  exact hor 11 18 (by decide +kernel) (by decide +kernel)
    (near.symm.trans (first.symm.trans (far.trans last)))

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

include read in
theorem turn19_joint [DecidableEq V] (r : SimpleGraphDartRotation.Data G)
    (s : SphericalSixStarSupply.Sphere G r) :
    ∃ b, Alternates G p b ∧
      (∃ f, answers G p b f [⟨v 0,v 7,true⟩]) ∧
      (∃ f, answers G p b f [⟨v 10,v 18,true⟩]) ∧
      ¬ ∃ f, answers G p b f [⟨v 0,v 7,true⟩,⟨v 10,v 18,true⟩] := by
  obtain ⟨_,b,alt⟩ := (test r s).mp (Profile.sound read turn19_checked)
  exact ⟨b,alt,coupled e read alt⟩

end
end FourColor.Layer
