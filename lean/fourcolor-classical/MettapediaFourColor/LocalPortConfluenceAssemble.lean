import MettapediaFourColor.LocalPortConfluenceFibre

/-!
# Assembling bijections over exterior classes
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling.Confluence
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment Pricing
open PlanarCuts.Measure PlanarCuts.Measure.Decagon
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096


noncomputable section

/-- A bijection on each fibre induces one map that keeps the key. -/
theorem glue {A B C : Type} (x : A → C) (y : B → C)
    (same : ∀ k, Nonempty ({u // x u = k} ≃ {v // y v = k})) :
    ∃ e : A ≃ B, ∀ u, x u = y (e u) := by
  let g := fun k => Classical.choice (same k)
  let e := (Equiv.sigmaFiberEquiv x).symm.trans
    ((Equiv.sigmaCongrRight g).trans (Equiv.sigmaFiberEquiv y))
  exact ⟨e,fun u => (g (x u) ⟨u,rfl⟩).property.symm⟩

variable {W : Type} {P : (W → Ink) → Prop} {G H : SimpleGraph W} {h p a b q v : W}

def readField : Sources P G h p a b q → (W → Ink)
  | .inl (.inl t) => t.val
  | .inl (.inr t) => t.val
  | .inr t => t.val

def within (H : SimpleGraph W) (P : (W → Ink) → Prop) (k : (W → Ink) → Prop)
    (u : W → Ink) := P u ∧ Vertex.Route H u = k

theorem keep (fail : Failure H G P) (k : (W → Ink) → Prop) :
    Failure H G (within H P k) := by
  refine ⟨?_,fun u m => fail.no u m.1⟩
  intro u w ok r
  have eq : Vertex.Route H u = Vertex.Route H w := by
    funext a
    exact propext ⟨fun m => (Moment.reverse ok r).trans m,fun m => r.trans m⟩
  rw [within,within,fail.stable ok r,eq]

def arm (k : (W → Ink) → Prop) :
    {u : Sources P G h p a b q // Vertex.Route H (readField u) = k} ≃
      Sources (within H P k) G h p a b q where
  toFun
    | ⟨.inl (.inl t),e⟩ => .inl (.inl ⟨_,t.2.1,t.2.2,e⟩)
    | ⟨.inl (.inr t),e⟩ => .inl (.inr ⟨_,t.2.1,t.2.2,e⟩)
    | ⟨.inr t,e⟩ => .inr ⟨_,t.2.1,t.2.2,e⟩
  invFun
    | .inl (.inl t) => ⟨.inl (.inl ⟨_,t.2.1,t.2.2.1⟩),t.2.2.2⟩
    | .inl (.inr t) => ⟨.inl (.inr ⟨_,t.2.1,t.2.2.1⟩),t.2.2.2⟩
    | .inr t => ⟨.inr ⟨_,t.2.1,t.2.2.1⟩,t.2.2.2⟩
  left_inv := by rintro ⟨(t|t)|t,e⟩ <;> rfl
  right_inv := by rintro ((t|t)|t) <;> rfl

def spoke (k : (W → Ink) → Prop) :
    {u : Fibre P G h v // Vertex.Route H u.val = k} ≃ Fibre (within H P k) G h v where
  toFun t := ⟨_,t.1.2.1,t.1.2.2,t.2⟩
  invFun t := ⟨⟨_,t.2.1,t.2.2.1⟩,t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- One bijection on all three marked inputs. Both directions use
components of the actual exterior. -/
theorem assemble (fail : Failure H G P)
    (iso : ∀ S, Failure H G S → Nonempty (Sources S G h p a b q ≃ Fibre S G h v)) :
    ∃ e : Sources P G h p a b q ≃ Fibre P G h v,
      ∀ t, Vertex.Route H (readField t) (e t).val ∧ Vertex.Route H (e t).val (readField t) := by
  obtain ⟨e,path⟩ := glue (fun t : Sources P G h p a b q => Vertex.Route H (readField t))
    (fun t : Fibre P G h v => Vertex.Route H t.val) (by
      intro k
      obtain ⟨a⟩ := iso _ (keep fail k)
      exact ⟨(arm k).trans (a.trans (spoke k).symm)⟩)
  refine ⟨e,fun t => ?_⟩
  have step : Vertex.Route H (readField t) = Vertex.Route H (e t).val := path t
  exact ⟨by rw [step]; exact .refl,by rw [← step]; exact .refl⟩

end
end FourColor.Augment.Local.Port.Dual.Rolling.Confluence
